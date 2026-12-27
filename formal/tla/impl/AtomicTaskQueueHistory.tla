----------------------- MODULE AtomicTaskQueueHistory -----------------------
\* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
EXTENDS AtomicTaskQueue

\* Use the same observer as the split queue. It sees exit start before
\* the release CAS and observes neither pointer loads nor retries.
VARIABLE candidates
INSTANCE SerialHistory
HistorySpec == Init /\ candidates = {Empty} /\ [][Next /\ Observe]_<<queue,candidates>>
=============================================================================
