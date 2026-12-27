-------------------------- MODULE SerialAccess --------------------------
\* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
EXTENDS AtomicTaskQueue

\* Every operation on the default serial gate is exclusive.
Writers == Ids
CONSTANTS AsyncIds, Fault
VARIABLES called, outcome, delivered
INSTANCE SerializedAccess

\* The adaptor starts exit only after protected work has completed.
Step == (Next /\ Scope /\ (exitStarted' \ exitStarted) \cap Waiting = {}) \/ \E i \in Ids : Upstream(i) \/ Finish(i)
AccessSpec == Init /\ AccessInit /\ [][Step]_vars /\ WF_vars(Step)
=============================================================================
