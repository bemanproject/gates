-------------------------- MODULE RwTaskQueueCounter --------------------------
\* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
EXTENDS RwTaskQueue, CounterClient

client == <<queue, data>>
ClientInit == Init /\ DataInit

\* Require reads before exit and normally writes before release. Submit
\* the report after both increments complete. Delivery publishes its read.
QueueStep ==
    /\ Next
    \* The detached list is available immediately on return from release.
    /\ DrainStep(released' \ released, batch', entered' \ entered, exited' \ exited)
    /\ (Report \in started' \ started => Jobs \subseteq exited /\ written = Jobs)
    /\ \A i \in released' \ released :
          /\ saved[i] # Unset
          /\ i = Report \/ Fault = "early" \/ i \in written
    /\ (Fault = "drop" => Report \notin exited')
    /\ answer' = (IF Report \in exited' THEN saved[Report] ELSE answer)
    /\ UNCHANGED <<value, saved, written>>

\* Service is fair over the finite set of remaining client and queue steps.
ClientNext ==
    \/ QueueStep
    \/ UNCHANGED queue /\ \E i \in Ids : Read(i, entered) \/ Write(i)
ClientSpec == ClientInit /\ [][ClientNext]_client /\ WF_client(ClientNext)

DrainOrder == Drained(exited)
Contained == WritesBeforeRelease(released)

\* A missing exit callback can leave an empty gate with no answer forever.
Delivered == (Report \in released) ~> (Report \in exited)
=============================================================================
