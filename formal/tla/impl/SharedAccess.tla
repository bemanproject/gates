-------------------------- MODULE SharedAccess --------------------------
\* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
EXTENDS RwTaskQueue

\* The shared queue supplies both reader and writer sets.
CONSTANT AsyncIds
VARIABLES called, outcome, delivered
INSTANCE SerializedAccess

Step == (Next /\ Scope) \/ \E i \in Ids : Upstream(i) \/ Finish(i)
AccessSpec == Init /\ AccessInit /\ [][Step]_vars /\ WF_vars(Step)
=============================================================================
