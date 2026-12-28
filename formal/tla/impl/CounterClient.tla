------------------------- MODULE CounterClient -------------------------
\* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
EXTENDS Naturals, DrainFrames

\* Two ordinary increments and one report. Each queue supplies its own dispatch steps.
VARIABLES value, saved, written, answer, drains

\* Keep the report distinct from every possible counter value.
Unset == 3
Jobs == {1,2}
Report == 3
data == <<value, saved, written, answer, drains>>

\* Each client starts at most once.
DataInit ==
    /\ value = 0 /\ saved = [i \in 1..3 |-> Unset]
    /\ drains = [i \in 1..3 |-> Frame(1, <<>>, <<>>)]
    /\ written = {} /\ answer = Unset

\* Read after enter dispatch and before release.
Read(i, entered) ==
    /\ i \in entered /\ saved[i] = Unset
    /\ saved' = [saved EXCEPT ![i] = value]
    /\ UNCHANGED <<value, written, answer, drains>>

\* The deliberate early-release mutation permits this write after exit.
Write(i) ==
    /\ i \in Jobs \ written /\ saved[i] # Unset
    /\ written' = written \cup {i} /\ value' = saved[i] + 1
    /\ UNCHANGED <<saved, answer, drains>>

\* At most two writers overlap, so a handoff has at most one successor.
\* The report starts after both exits. Track one frame per releasing job.
\* Consume the enter obligation on return, including an atomic enter/return.
Update(f, returns, exits) ==
    IF f.todo # <<>> /\ Head(f.todo) \in returns THEN TakeEnter(f)
    ELSE IF f.exits # <<>> /\ Head(f.exits) \in exits THEN TakeExit(f)
    ELSE f

DrainStep(created, ready, returns, exits) ==
    drains' = [i \in 1..3 |->
        IF i \in created THEN Frame(1,ready[i],<<i>>)
        ELSE Update(drains[i], returns, exits)]

\* An observed exit must leave no callback obligation for that release.
Drained(exits) == \A i \in exits : Empty(drains[i])

\* The first client obligation lost if release moves ahead of a write.
WritesBeforeRelease(released) == Jobs \cap released \subseteq written

\* Partial correctness and eventual output are independent obligations.
Correct == answer = Unset \/ answer = 2
Reported == <>(answer # Unset)
=============================================================================
