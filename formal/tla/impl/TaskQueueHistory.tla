------------------------- MODULE TaskQueueHistory -------------------------
\* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
EXTENDS TaskQueue

\* In the split queue, the release decrement starts the exit.
VARIABLE candidates
INSTANCE SerialHistory WITH exitStarted <- released

\* The initial history is empty. This is a prefix safety check only.
HistorySpec == Init /\ candidates = {Empty} /\ [][Next /\ Observe]_<<queue,candidates>>
=============================================================================
