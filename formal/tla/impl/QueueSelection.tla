---------------------------- MODULE QueueSelection ----------------------------
\* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
EXTENDS Naturals, Sequences

\* A reachable busy suffix. One writer holds the gate, request 1 waits.
\* Other writers reuse slots 2 and 3 only after exit. Collapse each new
\* publication and each successful release/pop to a single step.
CONSTANT Shared
VARIABLES owner, writers, reader
vars == <<owner, writers, reader>>
Init ==
    /\ owner = 2 /\ writers = IF Shared THEN <<>> ELSE <<1>>
    /\ reader = Shared

\* task_queue pushes onto head_. rw_task_queue pushes waiting writers
\* onto their own stack, leaving a queued reader on its separate list.
Arrive(i) ==
    /\ i # owner /\ i \notin {writers[k] : k \in DOMAIN writers}
    /\ writers' = <<i>> \o writers
    /\ UNCHANGED <<owner, reader>>

\* Each transfer completes one writer. No arrivals are needed for service.
Release ==
    /\ owner # 1
    /\ IF writers # <<>>
       THEN /\ owner' = Head(writers) /\ writers' = Tail(writers) /\ UNCHANGED reader
       ELSE /\ reader /\ owner' = 1 /\ reader' = FALSE /\ UNCHANGED writers

Next == Release \/ \E i \in {2,3} : Arrive(i)
Spec == Init /\ [][Next]_vars /\ WF_vars(Release)

\* Even fair transfers can repeatedly select the other slot.
Served == <>(owner = 1)
Transfers == (<>(owner = 1)) \/ ([]<>(owner = 2) /\ []<>(owner = 3))
=============================================================================
