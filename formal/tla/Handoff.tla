----------------------------- MODULE Handoff -----------------------------
\* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
EXTENDS GateProtocol

\* A (1) signals X on exit delivery. Worker C waits for X and then signals Y.
\* B (2) starts exit inside its enter callback. Its exit receiver waits for Y.
\* Mode chooses independent callbacks, inline handoff, deferred exit delivery
\* on a separate worker, or inline handoff with asynchronous waits.
CONSTANT Mode

\* C has sent Y. X is already recorded by A's exit delivery.
VARIABLE y

\* All protocol and client state.
state == <<vars, y>>

\* C starts waiting before either request begins.
Start == Init /\ y = FALSE

\* Both acquisitions succeed. B queues after A's enter callback returns.
\* In the independent case, B is admitted separately after A releases.
\* Starting exit and releasing are a single step for each request.
GateAction ==
    \/ /\ Acquire(1) /\ 1 \in success'
    \/ Admit(1)
    \/ /\ 1 \in returned /\ Acquire(2) /\ 2 \in success'
    \/ /\ 2 \in success /\ Release(1)
       /\ pending' = (IF Mode = "independent" THEN {} ELSE {2})
    \/ /\ 1 \in released /\ Admit(2)
    \/ Release(2)

\* With inline exit delivery, B's enter callback cannot return until its
\* nested exit receiver returns. An asynchronous wait lets it return at once.
CanReturn ==
    2 \in released /\
    (Mode = "deferred" \/ (2 \in exited /\ (Mode = "async" \/ y)))

\* Deliver enforces the handoff order, including when A can signal X.
\* Deferred delivery runs B's exit receiver after its enter callback returns.
Callback ==
    \/ Deliver(1)
    \/ /\ Deliver(2)
       /\ (returned' # returned => CanReturn)
       /\ (exited' # exited => Mode # "deferred" \/ 2 \in returned)

\* Client C can send Y only after X. No other thread can send it.
SignalY == 1 \in exited /\ ~y /\ y' = TRUE /\ UNCHANGED vars

\* Interleave callbacks, gate work and independent client work.
Advance == ((GateAction \/ Callback) /\ UNCHANGED y) \/ SignalY

\* Each action consumes a single-use event. Fairness cannot force a disabled callback.
HandoffSpec == Start /\ [][Advance]_state /\ WF_state(Advance)

\* Only B's receiver thread and worker C can block. Asynchronous waits free both.
Blocked ==
    IF Mode = "async" THEN {}
    ELSE (IF 2 \in exited /\ ~y THEN {"B"} ELSE {})
         \cup (IF 1 \notin exited THEN {"C"} ELSE {})

\* B needs C to send Y. C needs B to get past its wait only when B's
\* unfinished enter callback holds up delivery of A's exit. Otherwise
\* A can signal X independently of the blocked threads.
Required(t) ==
    IF t = "B" THEN {"C"}
    ELSE IF 2 \in batch[1] \ returned THEN {"B"} ELSE {}

\* Every member of a nonempty blocked group needs a member of that group.
\* Each wait in this example has exactly one route.
ThreadSafety ==
    ~(\E group \in SUBSET Blocked :
        group # {} /\ \A t \in group : Required(t) \cap group # {})

\* Gate steps never add blocked threads, even when they change callback order.
GateNeverBlocks == [][GateAction => Blocked' \subseteq Blocked]_state

\* Both requests actually run through release, even if a receiver gets stuck.
BothReleased == <>(released = {1, 2})

\* Any thread deadlock in this scenario occurs with no reservation left.
EmptyAtDeadlock == ~ThreadSafety => Outstanding = {}

\* Both waits finish, including when waiting uses asynchronous continuations.
ClientsFinish == <>(y /\ exited = {1, 2} /\ returned = {1, 2})
=============================================================================
