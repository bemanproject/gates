-------------------------- MODULE Dependencies --------------------------
\* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

\* A holds the reservation until B completes. Only the continuation of A may release it.
\* Blocking makes the caller wait on B. Otherwise A suspends and frees the thread.
\* Alternative lets B finish without acquiring the reservation.
\* Background enables unrelated work on another thread.
\* Regenerate starts a new job after every release instead of producing an answer.
CONSTANTS Blocking, Alternative, Background, Regenerate

\* owner tracks A from holding the reservation through release and reporting.
\* operation tracks B from creation to completion. thread records whether the caller is running,
\* available for other work or blocked. Each change of tick records one unrelated step.
VARIABLES owner, operation, thread, tick

\* The complete state, including unrelated activity that can continue during a deadlock.
vars == <<owner, operation, thread, tick>>

\* A holds the reservation, B has yet to start and the caller is running.
Init ==
    /\ owner = "holding" /\ operation = "new"
    /\ thread = "running" /\ tick = FALSE

\* A starts B and waits for completion, retaining the reservation in both waiting modes.
StartWait ==
    /\ owner = "holding" /\ operation = "new"
    /\ owner' = "waiting" /\ operation' = "pending"
    /\ thread' = IF Blocking THEN "blocked" ELSE "available"

\* B can complete when the reservation is free or an alternative completion is available. A can then resume.
CompleteB ==
    /\ operation = "pending" /\ (owner = "released" \/ Alternative)
    /\ operation' = "done"
    /\ thread' = "running"
    /\ UNCHANGED owner

\* After B finishes, the caller runs the continuation of A that releases the reservation.
Release ==
    /\ owner = "waiting" /\ operation = "done" /\ thread = "running"
    /\ owner' = "released"
    /\ UNCHANGED <<thread, operation>>

\* After release, A either reports the answer or starts another job with a fresh reservation.
Continue ==
    /\ owner = "released"
    /\ owner' = IF Regenerate THEN "holding" ELSE "answered"
    /\ operation' = IF Regenerate THEN "new" ELSE "done"
    /\ UNCHANGED thread

\* One step toward completing a job or starting its successor, independent of background activity.
Work == (StartWait \/ CompleteB \/ Release \/ Continue) /\ UNCHANGED tick

\* Either the job advances or the background thread takes an unrelated step.
Next == Work \/ (Background /\ tick' = ~tick /\ UNCHANGED <<owner, operation, thread>>)

\* Continuously enabled Work eventually runs. No assumption forces A to start exit.
\* A circular dependency can leave Work disabled indefinitely.
Spec == Init /\ [][Next]_vars /\ WF_vars(Work)

\* The caller and, when enabled, the unrelated thread that cannot release the reservation.
Threads == IF Background THEN {"caller", "other"} ELSE {"caller"}

\* Thread t is blocked waiting for B. Suspending A alone leaves the caller available.
BlockedOnB(t) == t = "caller" /\ thread = "blocked"

\* Each route lists the threads that must advance past their current waits for B to finish.
\* An empty route permits independent completion. Otherwise only the caller can release the reservation.
Routes ==
    (IF owner = "released" THEN {{}} ELSE {{"caller"}})
    \cup (IF Alternative THEN {{}} ELSE {})

\* Some nonempty group of blocked threads needs a member to advance past its wait on every route.
\* The caller can depend on itself even while the background thread continues to run.
CppDeadlock ==
    \E group \in SUBSET Threads :
        /\ group # {}
        /\ \A t \in group :
            /\ BlockedOnB(t)
            /\ \A route \in Routes : route \cap group # {}

\* No group of threads is deadlocked. The operations may still depend on one another indefinitely.
ThreadSafety == ~CppDeadlock

\* The application eventually reports an answer, even if background work can continue forever.
Progress == <>(owner = "answered")
=============================================================================
