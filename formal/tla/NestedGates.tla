--------------------------- MODULE NestedGates ---------------------------
\* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
EXTENDS Naturals

\* Each client retains its outer reservation until it gets the inner one.
\* "self" nests the same serial gate. "upgrade" retains a shared reservation
\* while requesting exclusive access. "opposite" and "retry" reverse gate
\* order. "ordered" uses the same order. Only retry uses try_acquire.
CONSTANTS Scenario, Blocking

\* One worker per client. In the upgrade case there is a single reader.
Clients == IF Scenario \in {"self", "upgrade"} THEN {1} ELSE {1,2}

\* The second gate conflicts with the first in the single-client cases.
Outer(i) == IF Scenario = "ordered" THEN 1 ELSE i
Inner(i) == IF Scenario = "ordered" THEN 2 ELSE IF Clients = {1} THEN i ELSE 3-i

\* pc records the outer and inner request path. Each busy result must be
\* followed by release before retrying. Completed clients do not restart.
VARIABLE pc

\* Initially every client is ready to acquire its first gate.
Start == pc = [i \in Clients |-> "ready"]

\* A client holds its first reservation through a busy result or a nested wait.
HasOuter(i) == pc[i] \in {"holding","waiting","busy","both"}

\* The identifiers of clients preventing admission at g.
Owners(g) == {i \in Clients : (HasOuter(i) /\ Outer(i) = g) \/ (pc[i] = "both" /\ Inner(i) = g)}

\* Enter the first gate, attempt the second, and either finish or back off.
\* An outer request unable to acquire stays ready. A waiting inner request
\* has priority over a fresh acquisition of a just-released gate.
Act(i) ==
    \/ /\ pc[i] = "ready" /\ Owners(Outer(i)) = {}
       /\ ~(\E j \in Clients : pc[j] = "waiting" /\ Inner(j) = Outer(i))
       /\ pc' = [pc EXCEPT ![i] = "holding"]
    \/ /\ pc[i] = "holding"
       /\ pc' = [pc EXCEPT ![i] = IF Owners(Inner(i)) = {} THEN "both"
                 ELSE IF Scenario = "retry" THEN "busy" ELSE "waiting"]
    \/ /\ pc[i] = "waiting" /\ Owners(Inner(i)) = {}
       /\ pc' = [pc EXCEPT ![i] = "both"]
    \/ /\ pc[i] = "busy" /\ pc' = [pc EXCEPT ![i] = "ready"]
    \/ /\ pc[i] = "both" /\ pc' = [pc EXCEPT ![i] = "done"]

\* Weak fairness for each worker. No assumption forces a waiting client to release.
NestedSpec ==
    /\ Start /\ [][\E i \in Clients : Act(i)]_pc
    /\ \A i \in Clients : WF_pc(Act(i))

\* A blocked group requires an owner in the group to release the requested gate.
ThreadSafety ==
    ~(\E group \in SUBSET Clients :
        /\ Blocking /\ group # {}
        /\ \A i \in group : pc[i] = "waiting" /\ Owners(Inner(i)) \cap group # {})

\* Both workers eventually finish. In retry mode a fair cycle can defeat this.
Progress == <>(\A i \in Clients : pc[i] = "done")

\* The retained-reservation diagnostics violate eventual exit. Retry need not.
Releases == \A i \in Clients : HasOuter(i) ~> ~HasOuter(i)

\* Both clients can see busy before either gives up its reservation.
NoDoubleBusy == ~(\A i \in Clients : pc[i] = "busy")
=============================================================================
