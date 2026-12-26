--------------------------- MODULE Application ---------------------------
\* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
EXTENDS Naturals, FiniteSets

\* Two increments share a counter. A final job reports its value after both finish.
\* Capacity bounds concurrent increment reservations. Scenario selects the scheduling assumptions
\* and the response to a failed speculative acquisition by the final job.
CONSTANTS Capacity, Scenario

\* The two increment jobs, excluding the final reporting job.
Jobs == 1..2

\* phase[i] identifies the next action of job i or records that it has finished.
\* saved[i] holds the value read by i once it reaches the write phase.
\* counter is the shared value. report tracks the final job from waiting through delivery or loss.
\* answer is the reported value, meaningful only once Answered holds.
\* busy indicates that unrelated work holds the gate during the final acquisition attempt.
VARIABLES phase, saved, counter, report, answer, busy

\* The complete client and gate state used to distinguish actions from stuttering.
vars == <<phase, saved, counter, report, answer, busy>>

\* Increment jobs that have entered but have yet to write and release.
Holders == {i \in Jobs : phase[i] \in {"read", "write"}}

\* Both increment jobs have written their results and released their reservations.
Done == \A i \in Jobs : phase[i] = "done"

\* Both increments are pending, the counter is zero and the reporting job is waiting.
Init ==
    /\ phase = [i \in Jobs |-> "pending"]
    /\ saved = [i \in Jobs |-> 0] /\ counter = 0
    /\ report = "waiting" /\ answer = 0 /\ busy = FALSE

\* Advances job i by one step. Admission requires spare capacity. The job then reads the counter
\* and later writes its saved value plus one, releasing its reservation in the same step as the write.
Increment(i) ==
    /\ \/ /\ phase[i] = "pending" /\ Cardinality(Holders) < Capacity
          /\ phase' = [phase EXCEPT ![i] = "read"]
          /\ UNCHANGED <<saved, counter>>
       \/ /\ phase[i] = "read"
          /\ saved' = [saved EXCEPT ![i] = counter]
          /\ phase' = [phase EXCEPT ![i] = "write"]
          /\ UNCHANGED counter
       \/ /\ phase[i] = "write"
          /\ counter' = saved[i] + 1
          /\ phase' = [phase EXCEPT ![i] = "done"]
          /\ UNCHANGED saved
    /\ UNCHANGED <<report, answer, busy>>

\* Advances the final job after both increments finish. In "ignore" and "fallback" an unrelated
\* holder forces a failed try. "ignore" loses the report. "fallback" queues until the holder leaves.
\* The ready job releases before a separate callback delivers the answer.
Finish ==
    /\ Done
    /\ \/ /\ report = "waiting"
          /\ busy' = (Scenario \in {"ignore", "fallback"})
          /\ report' = IF busy' THEN "try" ELSE "ready"
          /\ UNCHANGED answer
       \/ /\ report = "try" /\ busy
          /\ report' = IF Scenario = "fallback" THEN "queued" ELSE "lost"
          /\ UNCHANGED <<answer, busy>>
       \/ /\ report \in {"queued", "lost"} /\ busy
          /\ busy' = FALSE
          /\ report' = IF report = "queued" THEN "ready" ELSE "lost"
          /\ UNCHANGED answer
       \/ /\ report = "ready"
          /\ report' = "released"
          /\ UNCHANGED <<busy, answer>>
       \/ /\ report = "released"
          /\ report' = "answered" /\ answer' = counter
          /\ UNCHANGED busy
    /\ UNCHANGED <<phase, saved, counter>>

\* One enabled increment job takes a step.
Dispatch == \E i \in Jobs : Increment(i)

\* A job advances or the unrelated holder releases the gate.
Next == Dispatch \/ Finish

\* Continuously enabled dispatch and reporting eventually run. "unscheduled" removes dispatch
\* fairness. "delay" allows the final callback to remain pending forever after release.
Spec ==
    /\ Init /\ [][Next]_vars
    /\ (Scenario # "unscheduled" => WF_vars(Dispatch))
    /\ WF_vars(Finish /\ (Scenario # "delay" \/ report # "released"))

\* The final callback has delivered a result.
Answered == report = "answered"

\* Any reported answer includes both increments. This holds vacuously until an answer appears.
Correct == Answered => answer = 2

\* The application eventually reports an answer, regardless of its value.
Progress == <>Answered

\* Once the reporting job releases, the application eventually delivers its answer.
Delivery == (report = "released") ~> Answered
=============================================================================
