------------------------------ MODULE Fifo ------------------------------
\* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
EXTENDS GateProtocol, Sequences

\* A (1) holds the gate. The driver starts B (2), posts WaitY and starts
\* A's exit. B posts SignalX immediately in the reference application.
\* With Gated, B posts it inside the enter callback selected by A's release.
CONSTANT Gated

\* q stores ordinary work items for a single FIFO worker, outside receiver code.
\* x and y are persistent signals. Worker C starts blocked on X and sends Y.
\* blocked records that the FIFO worker actually began waiting for Y.
\* Exit callbacks have separate invocation (exited) and return (exitReturns) events.
\* posted remembers WaitY even after consumption.
VARIABLES q, x, y, blocked, exitReturns, posted

\* Jobs still in the queue, including the currently blocked job.
RangeQ == {q[i] : i \in DOMAIN q}

\* All gate, driver and worker state.
state == <<vars, q, x, y, blocked, exitReturns, posted>>

\* All application variables written by the driver.
driver == <<vars, q, exitReturns, posted>>

\* No work has been posted and neither signal has been sent.
Start ==
    /\ Init /\ posted = FALSE /\ q = <<>> /\ exitReturns = {}
    /\ x = FALSE /\ y = FALSE /\ blocked = FALSE

\* Set up A and invoke B. Only the gated version queues B for admission.
\* The reference start of B posts SignalX synchronously in Post below.
Setup ==
    \/ /\ Acquire(1) /\ 1 \in success'
    \/ Admit(1)
    \/ /\ 1 \notin returned /\ Deliver(1)
    \/ /\ Gated /\ 1 \in returned /\ Acquire(2) /\ 2 \in success'

\* The head may be consumed between posts. X records consumption of SignalX.
\* WaitY cannot be consumed before A releases in the gated case. In the
\* reference, release below is enabled by posting WaitY even if it runs early.
Post ==
    /\ 1 \in returned
    /\ UNCHANGED <<vars, exitReturns>>
    /\ \/ /\ ~Gated /\ ~x /\ "SignalX" \notin RangeQ
          /\ q' = Append(q, "SignalX")
       \/ /\ (IF Gated THEN 2 \in success ELSE x \/ "SignalX" \in RangeQ)
          /\ ~posted
          /\ q' = Append(q, "WaitY")

\* A releases after the driver's second call. B enters, posts, then starts
\* exit inside its enter receiver. No receiver ever waits on a worker.
Handoff ==
    \/ /\ posted /\ Release(1) /\ pending' = (IF Gated THEN {2} ELSE {})
       /\ UNCHANGED q
    \/ /\ 1 \in released /\ Admit(2) /\ UNCHANGED q
    \/ /\ 2 \notin entered /\ Deliver(2) /\ 2 \in entered'
       /\ q' = Append(q, "SignalX")
    \/ /\ Release(2) /\ UNCHANGED q
    \/ /\ Deliver(2) /\ (returned' # returned => 2 \in exitReturns)
       /\ entered' = entered /\ UNCHANGED q
    \/ /\ 1 \in released /\ Deliver(1) /\ UNCHANGED q

\* Each exit callback returns independently of the workers.
ReturnExit ==
    /\ \E i \in exited \ exitReturns : exitReturns' = exitReturns \cup {i}
    /\ UNCHANGED <<vars, q>>

\* Driver steps record whether the one WaitY item has ever been posted.
Drive ==
    /\ \/ /\ Setup /\ UNCHANGED <<q, exitReturns>>
       \/ Post
       \/ /\ Handoff /\ UNCHANGED exitReturns
       \/ ReturnExit
    /\ posted' = (posted \/ q' = Append(q, "WaitY"))
    /\ UNCHANGED <<x, y, blocked>>

\* The worker cannot skip the head. A wait remains at the head until Y arrives.
Worker ==
    /\ q # <<>>
    /\ UNCHANGED <<vars, exitReturns, posted, y>>
    /\ \/ /\ Head(q) = "SignalX" /\ x' = TRUE
          /\ q' = Tail(q) /\ UNCHANGED blocked
       \/ /\ Head(q) = "WaitY" /\ UNCHANGED x
          /\ \/ /\ ~y /\ ~blocked /\ blocked' = TRUE /\ UNCHANGED q
             \/ /\ y /\ q' = Tail(q) /\ blocked' = FALSE

\* C is the only source of Y.
SignalY == x /\ ~y /\ y' = TRUE /\ UNCHANGED <<driver, x, blocked>>

\* Any enabled driver or worker may run. Only finitely many steps can occur.
Advance == Drive \/ Worker \/ SignalY

\* Fairness excludes indefinite stuttering while a step is enabled.
FifoSpec == Start /\ [][Advance]_state /\ WF_state(Advance)

\* Both threads have blocked. C needs X from the sole FIFO worker, which
\* cannot reach SignalX until C sends Y. There is no alternative producer.
ThreadSafety == ~(blocked /\ ~y /\ ~x /\ "SignalX" \in RangeQ)

\* All expected requests have released and every enter and exit receiver has returned.
CallbacksDone ==
    /\ released = (IF Gated THEN {1, 2} ELSE {1})
    /\ returned = released /\ exitReturns = released

\* Callback return does not depend on progress of the ordinary work items.
AllReturned == <>CallbacksDone

\* The driver has posted both items and the worker has finished them.
Finished == <>(posted /\ x /\ y /\ q = <<>>)

\* A violation witnesses deadlock with the gate already empty and callbacks finished.
SafeAfterReturn == CallbacksDone => ThreadSafety
=============================================================================
