---------------------------- MODULE QueueRetry ----------------------------
\* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
EXTENDS TaskQueue

\* A failed weak CAS with unchanged head ordinarily stutters. Make retries
\* visible so fair attempts can be distinguished from successful updates.
VARIABLE tick
vars == <<queue, tick>>
Retry ==
    /\ \E i \in started \ (TryIds \cup published) : prior[i] = Top
    /\ tick' = ~tick /\ UNCHANGED queue
Advance == Next /\ UNCHANGED tick
Attempt == Retry \/ Advance
RetrySpec == Init /\ tick = FALSE /\ [][Attempt]_vars /\ WF_vars(Attempt)
ProgressSpec == RetrySpec /\ WF_vars(Advance)
=============================================================================
