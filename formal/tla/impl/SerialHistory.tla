------------------------- MODULE SerialHistory -------------------------
\* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
EXTENDS Naturals

\* Both queue algorithms supply the same visible events. An exit may
\* linearize between its start (exitStarted) and delivery (exited).
CONSTANTS TryIds, None, Blank
VARIABLES candidates, started, failed, finished, entered, returned, exitStarted, exited

\* Passive observer for the serial rules. Each candidate records successful
\* acquisitions (accepted), releases (left), the sole promised/admitted id
\* (owner), and the successor whose enter return each exit must await (after).
\* Ordinary acquisition may occur anywhere during start.

\* A serial admission can be folded into an empty acquisition or release:
\* its promise excludes other admissions until that same id is admitted.
Empty == [accepted |-> {}, left |-> {}, owner |-> None, after |-> Blank]

\* Linearize any subset of pending ordinary calls in any order. If empty,
\* the first such call reserves the gate. Acquisition order among other
\* waiters is immaterial because the serial gate does not require FIFO.
Accept(a, calls) ==
    UNION {{[a EXCEPT !.accepted = a.accepted \cup add, !.owner = i] :
             i \in IF a.owner = None /\ add # {} THEN add ELSE {a.owner}} :
             add \in SUBSET (calls \ (a.accepted \cup TryIds))}

\* A started exit can release up to its exit delivery. Select exactly one
\* waiter if there is one. Remember the resulting callback order constraint.
Leave(a, exits) ==
    LET w == a.accepted \ (a.left \cup {a.owner})
    IN IF a.owner \notin exits THEN {a}
       ELSE {a} \cup {[a EXCEPT !.left = a.left \cup {a.owner},
                                 !.owner = i, !.after[a.owner] = i] :
                       i \in IF w = {} THEN {None} ELSE w}

\* All silent extensions between observed actions. At most one release can
\* occur in this interval: the next owner must first begin its callback.
\* Calls can register on either side of the release.
Extend(a, calls, exits) ==
    UNION {UNION {Accept(d, calls) : d \in Leave(b, exits)} :
           b \in Accept(a, calls)}

\* Try has a single atomic decision point. A failed try never changes ownership.
Attempt(a, tries, failures) ==
    IF tries = {} THEN {a}
    ELSE IF tries \subseteq failures THEN (IF a.owner = None THEN {} ELSE {a})
    ELSE IF a.owner # None THEN {}
    ELSE {[a EXCEPT !.owner = i, !.accepted = a.accepted \cup {i}] : i \in tries}

\* Observe start returns, enter invocations and exit deliveries. Every
\* successful start must have acquired by return. Do not rely on an inline
\* callback identity or on a particular scheduling thread.
Matches(a, starts, begins, ends, returns) ==
    /\ starts \subseteq a.accepted
    /\ begins \subseteq {a.owner}
    /\ ends \subseteq a.left
    /\ \A i \in ends : a.after[i] = None \/ a.after[i] \in returns

\* Record all remaining explanations. Never disable a concrete queue step.
Observe ==
    LET tries == (started' \ started) \cap TryIds
        choices == UNION {Attempt(a, tries, failed') : a \in candidates}
        compatible == {a \in choices :
            Matches(a, finished' \ failed', entered' \ entered, exited', returned')}
    IN candidates' =
        IF started' # started \/ exitStarted' # exitStarted
        THEN UNION {Extend(a, started', exitStarted') : a \in compatible}
        ELSE compatible

\* An empty set rules out even the relaxed projection of the paper rules.
Explainable == candidates # {}
=============================================================================
