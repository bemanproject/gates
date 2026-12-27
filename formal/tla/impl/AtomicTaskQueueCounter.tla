----------------------- MODULE AtomicTaskQueueCounter -----------------------
\* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
EXTENDS AtomicTaskQueue, CounterClient

\* Use the same two increments and observer as TaskQueueCounter.
CONSTANT Fault
client == <<queue, data>>
ClientInit == Init /\ DataInit

\* Work finishes before exit starts. The successful release CAS supplies
\* the successor to the drain, with no separate pop step.
QueueStep ==
    /\ Next
    /\ (Report \in started' \ started => Jobs \subseteq exited /\ written = Jobs)
    /\ \A i \in exitStarted' \ exitStarted :
          /\ saved[i] # Unset
          /\ i = Report \/ Fault = "early" \/ i \in written
    /\ \A i \in returned' \ returned : saved[i] # Unset
    /\ LET ready == [i \in Ids |-> IF successor'[i] = None THEN <<>> ELSE <<successor'[i]>>]
       IN DrainStep(released' \ released, ready, returned' \ returned, exited' \ exited)
    /\ (Fault = "drop" => Report \notin exited')
    /\ answer' = (IF Report \in exited' THEN saved[Report] ELSE answer)
    /\ UNCHANGED <<value, saved, written>>

ClientNext ==
    \/ QueueStep
    \/ UNCHANGED queue /\ \E i \in Ids : Read(i, entered) \/ Write(i)
ClientSpec == ClientInit /\ [][ClientNext]_client /\ WF_client(ClientNext)

DrainOrder == Drained(exited)
Contained == WritesBeforeRelease(released)
Delivered == (Report \in released) ~> (Report \in exited)
=============================================================================
