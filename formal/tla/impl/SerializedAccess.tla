---------------------------- MODULE SerializedAccess ----------------------------
\* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
EXTENDS Naturals

\* Supplied by either concrete queue. Only the callback boundary and
\* reservations are visible to the adaptor.
CONSTANTS Ids, Writers, Fault
VARIABLES queue, entered, released, exited, failed, Holding

\* within(scope, upstream | then/let_value(invoke)). A successful scope
\* runs the upstream sender. Only its value path calls the function.
CONSTANT AsyncIds
Outcomes == {"value", "error", "stopped"}
VARIABLES called, outcome, delivered
access == <<called, outcome, delivered>>
vars == <<queue, access>>
Waiting == {i \in Ids : outcome[i] = "pending"}
Working == called \cap Waiting

AccessInit ==
    /\ called = {}
    /\ outcome = [i \in Ids |-> "pending"] /\ delivered = {}

\* then finishes inside the call. let_value starts inner work that can
\* outlive the invocation. Upstream error and stopped bypass both.
Upstream(i) ==
    /\ i \in (entered \cap Waiting) \ called
    /\ \/ /\ called' = called \cup {i}
          /\ IF i \in AsyncIds THEN UNCHANGED outcome
             ELSE \E r \in {"value","error"} : outcome' = [outcome EXCEPT ![i] = r]
       \/ /\ UNCHANGED called
          /\ \E r \in {"error","stopped"} : outcome' = [outcome EXCEPT ![i] = r]
    /\ UNCHANGED <<queue, delivered>>

\* Model completion of the inner sender independently of other starts.
Finish(i) ==
    /\ i \in Working
    /\ \E r \in Outcomes : outcome' = [outcome EXCEPT ![i] = r]
    /\ UNCHANGED <<queue, called, delivered>>

\* A failed try signals busy without running upstream. Normal delivery
\* awaits exit. The mutation lets an async function release after launch.
Scope ==
    /\ \A i \in released' \ released :
          i \notin Waiting \/ (Fault = "early" /\ i \in Working)
    /\ outcome' = [i \in Ids |-> IF i \in failed' THEN "busy" ELSE outcome[i]]
    /\ delivered' = failed' \cup exited'
    /\ UNCHANGED called

\* Check actual protected work separately from the gate's reservations.
NoOverlap ==
    [][\A i \in called' \ called :
         IF i \in Writers THEN Working = {} ELSE Working \cap Writers = {}]_vars
Covered == Working \subseteq Holding
BusySkips == failed \cap called = {} /\ failed = {i \in Ids : outcome[i] = "busy"}
Order == delivered \cap Waiting = {} /\ called \subseteq entered
Done == <>(delivered = Ids)
=============================================================================
