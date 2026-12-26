-------------------------- MODULE SerialAccess --------------------------
\* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
EXTENDS TaskQueue

\* Every operation on the default serial gate is exclusive.
Writers == Ids
CONSTANT AsyncIds
VARIABLES called, outcome, delivered
INSTANCE SerializedAccess

Step == (Next /\ Scope) \/ \E i \in Ids : Upstream(i) \/ Finish(i)
AccessSpec == Init /\ AccessInit /\ [][Step]_vars /\ WF_vars(Step)
=============================================================================
