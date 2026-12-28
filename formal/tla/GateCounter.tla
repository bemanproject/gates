----------------------------- MODULE GateCounter -----------------------------
\* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
EXTENDS GateTransitions

\* Jobs 1 and 2 increment. Jobs 3 and 4 observe the result. Early allows
\* reporting before the producers finish. Reads and writes are atomic.
CONSTANT Early

\* saved records each read, including the two final answers. writes is
\* the set of completed increments. first records which increment wrote first.
VARIABLES saved, writes, first, counter

\* All application variables, including read results that survive delivery.
data == <<saved, writes, first, counter>>

\* Combined gate and client state.
client == <<paper, data>>

\* A value outside the possible counter range 0..2 denotes a missing read.
Unread == 3

\* No job has read the counter yet.
CounterInit ==
    /\ EmptyGate /\ saved = [i \in Ids |-> Unread]
    /\ writes = {} /\ first = 0 /\ counter = 0

\* Ordinary acquisition. The continuation normally waits for both exit completions.
Submit(i) ==
    /\ i \in {1,2} \/ Early \/ {1,2} \subseteq exited
    /\ Request(i, FALSE) /\ UNCHANGED data

\* Work executes inside the enter receiver and finishes before it returns.
Read(i) ==
    /\ i \in entered /\ saved[i] = Unread
    /\ saved' = [saved EXCEPT ![i] = counter]
    /\ UNCHANGED <<paper, writes, first, counter>>

\* The write uses the saved value so overlapping increments can lose an update.
Write(i) ==
    /\ i \in {1,2} \ writes /\ saved[i] # Unread
    /\ counter' = saved[i]+1 /\ writes' = writes \cup {i}
    /\ first' = (IF first = 0 THEN i ELSE first)
    /\ UNCHANGED <<paper, saved>>

\* Model schedules with immediate admission at submission or after a release.
\* No job queues here. The other models explore delayed promises and batches.
ClientStep ==
    \E i \in Ids :
        \/ /\ Eligible(i) /\ Submit(i)
        \/ Read(i) \/ Write(i)
        \/ /\ UNCHANGED data
           /\ \/ Grant(i)
              \/ /\ Notify(i)
                 /\ (returned' # returned => (i \in writes \/ (i > 2 /\ saved[i] # Unread)))
              \/ /\ i \in returned /\ Relinquish(i)

\* Finite single-use jobs. A continuously enabled client step eventually executes.
CounterSpec == CounterInit /\ [][ClientStep]_client /\ WF_client(ClientStep)

\* Each reported value must be two.
Correct == \A i \in exited \cap {3,4} : saved[i] = 2

\* All results are eventually reported.
Reported == <>(exited = Ids)

\* Negative reachability checks exercise both orders and concurrent observers.
NotFirstOne == first # 1
NotFirstTwo == first # 2
NoConcurrentReads == ~({3,4} \subseteq Holding /\ saved[3] = 2 /\ saved[4] = 2)
=============================================================================
