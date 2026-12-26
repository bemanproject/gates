-------------------------- MODULE TaskQueueCounter --------------------------
\* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
EXTENDS TaskQueue

\* Two ordinary increments and one report. Requests use the concrete stack,
\* counter and dispatch steps. Client actions are interleaved atomic operations.
VARIABLES value, saved, written, answer

\* Keep the report distinct from every possible counter value.
Unset == 3
Jobs == {1,2}
Report == 3
data == <<value, saved, written, answer>>
client == <<queue, data>>

\* Each client starts at most once.
ClientInit ==
    /\ Init /\ value = 0 /\ saved = [i \in Ids |-> Unset]
    /\ written = {} /\ answer = Unset

\* Read inside the enter callback, after admission.
Read(i) ==
    /\ i \in entered /\ saved[i] = Unset
    /\ saved' = [saved EXCEPT ![i] = value]
    /\ UNCHANGED <<queue, value, written, answer>>

\* The deliberate early-release mutation permits this write after exit.
Write(i) ==
    /\ i \in Jobs \ written /\ saved[i] # Unset
    /\ written' = written \cup {i} /\ value' = saved[i] + 1
    /\ UNCHANGED <<queue, saved, answer>>

\* Require reads before exit and normally writes before release. Submit
\* the report after both increments complete. Delivery publishes its read.
QueueStep ==
    /\ Next
    /\ (Report \in started' \ started => Jobs \subseteq exited /\ written = Jobs)
    /\ \A i \in released' \ released :
          /\ saved[i] # Unset
          /\ i = Report \/ Fault = "early" \/ i \in written
    /\ \A i \in returned' \ returned : saved[i] # Unset
    /\ (Fault = "drop" => Report \notin exited')
    /\ answer' = (IF Report \in exited' THEN saved[Report] ELSE answer)
    /\ UNCHANGED <<value, saved, written>>

\* Service is fair over the finite set of remaining client and queue steps.
ClientNext == QueueStep \/ \E i \in Ids : Read(i) \/ Write(i)
ClientSpec == ClientInit /\ [][ClientNext]_client /\ WF_client(ClientNext)

\* The first client obligation lost if release moves ahead of a write.
Contained == Jobs \cap released \subseteq written

\* Partial correctness and eventual output are independent obligations.
Correct == answer = Unset \/ answer = 2
Reported == <>(answer # Unset)

\* A missing exit callback can leave an empty gate with no answer forever.
Delivered == (Report \in released) ~> (Report \in exited)
=============================================================================
