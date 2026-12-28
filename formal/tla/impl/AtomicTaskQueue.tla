-------------------------- MODULE AtomicTaskQueue --------------------------
\* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
EXTENDS Naturals, Sequences, FiniteSets

\* Single-pointer serial queue. Each node has a distinct, single-use address.
\* slot describes the chain reachable from one atomic pointer. Only its
\* head is compared by CAS. A nonempty chain has immutable pending links.
CONSTANTS N, TryIds
Ids == 1..N
None == 0
Idle == N + 1
Blank == [i \in Ids |-> None]

\* <<Idle>> denotes the idle marker, <<>> a null pointer (occupied),
\* and <<i,...>> an occupied queue with i at the head of the waiter stack.
VARIABLES slot, expected, started, acquired, direct, failed, finished,
          admitted, entered, returned, exitStarted, released, successor, exited
Top == IF slot = <<>> THEN None ELSE Head(slot)
starts == <<started, acquired, direct, failed, finished>>
delivery == <<entered, returned, exitStarted, successor, exited>>
queue == <<slot, expected, starts, admitted, released, delivery>>

Init ==
    /\ slot = <<Idle>> /\ expected = Blank
    /\ started = {} /\ acquired = {} /\ direct = {} /\ failed = {} /\ finished = {}
    /\ admitted = {} /\ entered = {} /\ returned = {} /\ exitStarted = {}
    /\ released = {} /\ successor = Blank /\ exited = {}

\* A producer loads the head. It may be suspended before its first CAS.
Load(i) ==
    /\ i \notin started \cup TryIds
    /\ started' = started \cup {i}
    /\ expected' = [expected EXCEPT ![i] = Top]
    /\ UNCHANGED <<slot, acquired, direct, failed, finished, admitted, released, delivery>>

\* Failed CAS refreshes the expectation. Reconsider idle versus occupied
\* on every retry. A spurious failure without a head change stutters.
Retry(i) ==
    /\ i \in (started \ (acquired \cup failed)) \cup (exitStarted \ released)
    /\ expected[i] # Top
    /\ expected' = [expected EXCEPT ![i] = Top]
    /\ UNCHANGED <<slot, starts, admitted, released, delivery>>

\* Ordinary acquisition commits here. Reserve this caller directly on
\* idle, otherwise publish it. A published node needs no further update.
Acquire(i) ==
    /\ i \in started \ (acquired \cup TryIds) /\ expected[i] = Top
    /\ acquired' = acquired \cup {i}
    /\ IF Top = Idle
       THEN /\ slot' = <<>> /\ direct' = direct \cup {i}
            /\ admitted' = admitted \cup {i}
       ELSE /\ slot' = <<i>> \o slot /\ UNCHANGED <<direct, admitted>>
    /\ expected' = [expected EXCEPT ![i] = None]
    /\ UNCHANGED <<started, failed, finished, released, delivery>>

\* One strong CAS from idle to null. A failed try signals busy and returns.
Try(i) ==
    /\ i \in TryIds \ started
    /\ started' = started \cup {i}
    /\ IF Top = Idle
       THEN /\ slot' = <<>> /\ acquired' = acquired \cup {i}
            /\ direct' = direct \cup {i} /\ admitted' = admitted \cup {i}
            /\ UNCHANGED <<failed, finished>>
       ELSE /\ failed' = failed \cup {i} /\ finished' = finished \cup {i}
            /\ UNCHANGED <<slot, acquired, direct, admitted>>
    /\ UNCHANGED <<expected, released, delivery>>

\* A queued start may return before or after its callback. A direct
\* start waits for its own inline callback to return.
ReturnStart(i) ==
    /\ i \in acquired \ finished
    /\ i \notin direct \/ i \in returned
    /\ finished' = finished \cup {i}
    /\ UNCHANGED <<slot, expected, started, acquired, direct, failed, admitted, released, delivery>>

\* Exit can start inside the enter callback. Producers can race the
\* holder between this load and the release CAS.
BeginExit(i) ==
    /\ i \in entered \ exitStarted
    /\ exitStarted' = exitStarted \cup {i}
    /\ expected' = [expected EXCEPT ![i] = Top]
    /\ UNCHANGED <<slot, starts, admitted, entered, returned, released, successor, exited>>

\* Only the holder removes nodes. CAS null to idle, or pop and reserve
\* the successor in one update. Popping the last waiter leaves null.
Release(i) ==
    /\ i \in exitStarted \ released /\ expected[i] = Top
    /\ released' = released \cup {i}
    /\ IF Top = None
       THEN /\ slot' = <<Idle>> /\ UNCHANGED <<admitted, successor>>
       ELSE /\ slot' = Tail(slot) /\ admitted' = admitted \cup {Top}
            /\ successor' = [successor EXCEPT ![i] = Top]
    /\ expected' = [expected EXCEPT ![i] = None]
    /\ UNCHANGED <<starts, entered, returned, exitStarted, exited>>

\* As in TaskQueue, abstract the drain at enter invocation, return and
\* exit delivery. No exit may overtake the return of its selected enter.
Callback(i) ==
    /\ \/ /\ i \in admitted \ entered /\ entered' = entered \cup {i}
          /\ UNCHANGED <<returned, exited>>
       \/ /\ i \in entered \ returned /\ returned' = returned \cup {i}
          /\ UNCHANGED <<entered, exited>>
       \/ /\ i \in released \ exited
          /\ successor[i] = None \/ successor[i] \in returned
          /\ exited' = exited \cup {i} /\ UNCHANGED <<entered, returned>>
    /\ UNCHANGED <<slot, expected, starts, admitted, exitStarted, released, successor>>

Next == \E i \in Ids : Load(i) \/ Retry(i) \/ Acquire(i) \/ Try(i)
                       \/ ReturnStart(i) \/ BeginExit(i) \/ Release(i) \/ Callback(i)
Spec == Init /\ [][Next]_queue /\ WF_queue(Next)

\* Compare the concrete chain with the logical waiting set. Keep the
\* occupancy check separate so an idle gap during handoff is visible.
Waiters == acquired \ admitted
Holding == admitted \ released
Conservation ==
    /\ admitted \subseteq acquired /\ failed \cap acquired = {}
    /\ IF Top = Idle THEN slot = <<Idle>> /\ Waiters = {}
       ELSE Waiters = {slot[k] : k \in DOMAIN slot} /\ Cardinality(Waiters) = Len(slot)
Exclusive == Cardinality(Holding) = (IF Top = Idle THEN 0 ELSE 1)

\* Every admission comes from one direct start or a unique handoff.
UniqueAdmission ==
    LET sources == {i \in released : successor[i] # None}
    IN /\ admitted = direct \cup {successor[i] : i \in sources}
       /\ Cardinality(admitted) = Cardinality(direct) + Cardinality(sources)

\* Check each decision against the logical pre-state, independently of Top.
Handoff == [][\A i \in released' \ released :
                IF Waiters = {} THEN successor'[i] = None
                ELSE successor'[i] \in Waiters /\ admitted' \ admitted = {successor'[i]}]_queue

\* On an idle ordinary acquisition the caller itself must enter inline.
DirectAdmission ==
    [][\A i \in (acquired' \ acquired) \ TryIds :
         IF Holding = {} THEN admitted' \ admitted = {i}
         ELSE admitted' = admitted]_queue
CallbackOrder ==
    /\ returned \subseteq entered /\ entered \subseteq admitted
    /\ exited \subseteq released /\ released \subseteq entered
    /\ finished \cap direct \subseteq returned
    /\ \A i \in exited : successor[i] = None \/ successor[i] \in returned

\* Reuse the split queue's observable bypass test. Also check every
\* decision against committed acquisitions, including unfinished starts.
Known == (finished \ failed) \ released
TrySnapshot == [][(admitted' \ admitted) \cap TryIds # {} => Known = {}]_queue
TryDecision == [][\A i \in (started' \ started) \cap TryIds :
                    (i \in failed') = (acquired \ released # {})]_queue
Complete == <>(finished = Ids /\ returned = Ids \ failed /\ exited = Ids \ failed)

\* Negated witness. A paused producer need not return for its queued
\* node to be handed off, run and release its reservation.
NoEarlyDelivery == exited \subseteq finished \cup direct

\* Negated witness. A try can race the last waiter's handoff before
\* its callback starts. It must observe an occupied queue despite null.
NoTryDuringHandoff ==
    [][(started' \ started) \cap TryIds # {} =>
       ~(Top = None /\ (Holding \ direct) \ entered # {})]_queue
=============================================================================
