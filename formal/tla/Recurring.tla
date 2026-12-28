---------------------------- MODULE Recurring ----------------------------
\* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
EXTENDS Naturals

\* A distinguished writer waits behind two reusable clients. In serial mode
\* they are writers. In shared mode readers can join while a writer waits.
\* Each release completes its callbacks before that slot can be reused.
CONSTANT Shared
VARIABLES holders, waiting, done

\* A successful writer (0) awaits admission. The first client owns the gate.
Start == holders = {1} /\ waiting = {0} /\ done = FALSE
state == <<holders, waiting, done>>

\* Each slot starts a fresh ordinary request only after completing the previous one.
Arrive(i) ==
    /\ i \notin holders \cup waiting /\ ~done
    /\ IF Shared /\ 0 \notin holders
       THEN holders' = holders \cup {i} /\ UNCHANGED waiting
       ELSE waiting' = waiting \cup {i} /\ UNCHANGED holders
    /\ UNCHANGED done

\* Choose a compatible nonempty batch if the last owner leaves with waiters.
\* Admission is folded into release. No selection is required to be fair.
Finish(i) ==
    /\ i \in holders
    /\ \E p \in SUBSET waiting :
        /\ IF holders = {i} /\ waiting # {}
           THEN p # {} /\ ((Shared /\ 0 \notin p) \/ (\E j \in waiting : p = {j}))
           ELSE p = {}
        /\ holders' = (holders \ {i}) \cup p /\ waiting' = waiting \ p
    /\ done' = (done \/ i = 0)

\* Every continuously active holder eventually finishes.
RecurringSpec ==
    /\ Start
    /\ [][(\E i \in {1,2} : Arrive(i)) \/ (\E i \in 0..2 : Finish(i))]_state
    /\ \A i \in 0..2 : WF_state(Finish(i))

\* A failure witnesses starvation and violates the unrestricted G10 obligation.
WriterAdmitted == <>(0 \in holders)
=============================================================================
