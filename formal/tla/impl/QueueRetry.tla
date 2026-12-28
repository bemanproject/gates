---------------------------- MODULE QueueRetry ----------------------------
\* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
EXTENDS AtomicTaskQueue

\* A failed weak CAS with unchanged head ordinarily stutters. Make retries
\* visible so fair attempts can be distinguished from successful updates.
VARIABLE tick
vars == <<queue, tick>>
Spurious ==
    /\ \E i \in started \ (TryIds \cup acquired) : expected[i] = Top
    /\ tick' = ~tick /\ UNCHANGED queue
Advance == Next /\ UNCHANGED tick
Attempt == Spurious \/ Advance
RetrySpec == Init /\ tick = FALSE /\ [][Attempt]_vars /\ WF_vars(Attempt)
ProgressSpec == RetrySpec /\ WF_vars(Advance)
=============================================================================
