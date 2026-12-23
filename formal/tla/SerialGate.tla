--------------------------- MODULE SerialGate ---------------------------
\* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
EXTENDS FiniteSets, Naturals

(* Two clients can repeatedly enter and leave a single gate. The state
   records only who holds it. There is no queue, cancellation or fairness
   assumption. MutualExclusion asks whether the clients can overlap. *)

CONSTANT AllowDoubleAdmission
VARIABLE holders

Init == holders = {}

(* Testing availability and taking the gate form one atomic action.
   SerialGateDoubleAdmit.cfg relaxes the empty-gate guard so that two
   consecutive entries by different clients must violate the invariant. *)
Enter(id) ==
    /\ id \notin holders
    /\ holders = {} \/ AllowDoubleAdmission
    /\ holders' = holders \cup {id}

Leave(id) ==
    /\ id \in holders
    /\ holders' = holders \ {id}

Next == \E id \in {1, 2} : Enter(id) \/ Leave(id)

MutualExclusion == Cardinality(holders) <= 1
=========================================================================
