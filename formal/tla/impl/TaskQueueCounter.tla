-------------------------- MODULE TaskQueueCounter --------------------------
\* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
EXTENDS TaskQueue, CounterClient

client == <<queue, data>>
ClientInit == Init /\ DataInit

\* Require reads before exit and normally writes before release. Submit
\* the report after both increments complete. Delivery publishes its read.
QueueStep ==
    /\ Next
    \* A serial release that owes a pop creates its frame only after detach.
    /\ LET before == IF handing THEN {popper} ELSE {}
           after == IF handing' THEN {popper'} ELSE {}
           created == (released' \ after) \ (released \ before)
           ready == [i \in Ids |-> IF successor'[i] = None THEN <<>> ELSE <<successor'[i]>>]
       IN DrainStep(created, ready, returned' \ returned, exited' \ exited)
    /\ (Report \in started' \ started => Jobs \subseteq exited /\ written = Jobs)
    /\ \A i \in released' \ released :
          /\ saved[i] # Unset
          /\ i = Report \/ Fault = "early" \/ i \in written
    /\ \A i \in returned' \ returned : saved[i] # Unset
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
