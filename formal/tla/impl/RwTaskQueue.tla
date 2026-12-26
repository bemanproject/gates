---------------------------- MODULE RwTaskQueue ----------------------------
\* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
EXTENDS Integers, Sequences, FiniteSets

\* One call per id. A Start or Release is one synchronized_value::apply.
\* The callbacks run separately, outside that critical section.
CONSTANTS N, Readers, TryIds, Fault
Ids == 1..N
Writers == Ids \ Readers
Members(s) == {s[k] : k \in DOMAIN s}

\* nr and writer model the active fields. Queue lengths represent waiting
\* counts. batch[i] belongs to the drain started by release of i.
VARIABLES nr, writer, readers, writers, batch, detached,
          started, failed, admitted, entered, released, exited
queue == <<nr, writer, readers, writers, batch, detached, started, failed,
           admitted, entered, released, exited>>

Init ==
    /\ nr = 0 /\ writer = FALSE /\ readers = <<>> /\ writers = <<>>
    /\ batch = [i \in Ids |-> <<>>]
    /\ detached = batch
    /\ started = {} /\ failed = {} /\ admitted = {}
    /\ entered = {} /\ released = {} /\ exited = {}

\* A waiting writer closes admission to new readers, including tries.
CanAdmit(i) ==
    ~writer /\ writers = <<>> /\ (i \in Readers \/ (nr = 0 /\ readers = <<>>))

Start(i) ==
    /\ i \notin started /\ started' = started \cup {i}
    /\ IF CanAdmit(i)
       THEN /\ admitted' = admitted \cup {i}
            /\ nr' = IF i \in Readers THEN nr + 1 ELSE nr
            /\ writer' = (i \in Writers)
            /\ UNCHANGED <<readers, writers, failed>>
       ELSE IF i \in TryIds
            THEN /\ failed' = failed \cup {i}
                 /\ UNCHANGED <<nr, writer, readers, writers, admitted>>
            ELSE /\ readers' = IF i \in Readers THEN <<i>> \o readers ELSE readers
                 /\ writers' = IF i \in Writers THEN <<i>> \o writers ELSE writers
                 /\ UNCHANGED <<nr, writer, admitted, failed>>
    /\ UNCHANGED <<batch, detached, entered, released, exited>>

\* Last departure reserves either the newest writer or all queued readers
\* before any callback can run. The mutation counts just the first reader.
Release(i) ==
    /\ i \in entered \ released
    /\ LET remaining == IF i \in Readers THEN nr - 1 ELSE nr
           pick == remaining = 0 /\ writers # <<>>
                   /\ (Fault # "readerFirst" \/ readers = <<>>)
           take == remaining = 0 /\ ~pick
           ready == IF pick THEN <<Head(writers)>> ELSE IF take THEN readers ELSE <<>>
       IN /\ writer' = pick
          /\ nr' = IF take THEN (IF Fault = "short" /\ Len(readers) > 1
                                 THEN 1 ELSE Len(readers)) ELSE remaining
          /\ writers' = IF pick THEN Tail(writers) ELSE writers
          /\ readers' = IF take THEN <<>> ELSE readers
          /\ detached' = [detached EXCEPT ![i] = ready]
          /\ batch' = [batch EXCEPT ![i] = ready]
          /\ admitted' = admitted \cup Members(ready)
    /\ released' = released \cup {i}
    /\ UNCHANGED <<started, failed, entered, exited>>

\* Consume a detached list in order. Enter returns after starting async
\* work, which may finish before the next enter. Direct admissions have no list.
Pending == UNION {Members(batch[j]) : j \in Ids}
Enter(i) ==
    /\ i \in admitted \ entered
    /\ \/ /\ i \notin Pending /\ UNCHANGED batch
       \/ \E j \in Ids :
            /\ batch[j] # <<>> /\ Head(batch[j]) = i
            /\ batch' = [batch EXCEPT ![j] = Tail(@)]
    /\ entered' = entered \cup {i}
    /\ UNCHANGED <<nr, writer, readers, writers, detached, started, failed, admitted, released, exited>>

Exit(i) ==
    /\ i \in released \ exited /\ batch[i] = <<>>
    /\ exited' = exited \cup {i}
    /\ UNCHANGED <<nr, writer, readers, writers, batch, detached, started, failed, admitted, entered, released>>

Next == \E i \in Ids : Start(i) \/ Enter(i) \/ Release(i) \/ Exit(i)
Spec == Init /\ [][Next]_queue /\ WF_queue(Next)

\* Admission includes detached readers whose callback hasn't started.
Holding == admitted \ released
Compatible == Holding \cap Writers = {} \/ Cardinality(Holding) = 1
Reservations ==
    /\ nr = Cardinality(Holding \cap Readers)
    /\ writer = (Holding \cap Writers # {})
    /\ \A i \in exited : Members(detached[i]) \subseteq entered
    /\ Pending \subseteq (Holding \ entered)
    /\ started = failed \cup admitted \cup Members(readers) \cup Members(writers)
    /\ Cardinality(started) = Cardinality(failed) + Cardinality(admitted)
                              + Len(readers) + Len(writers)
    /\ failed \subseteq TryIds /\ exited \subseteq released
    /\ (Members(readers) \cup Members(writers)) \cap TryIds = {}

\* Check speculative outcomes against outstanding logical operations.
TryDecision ==
    [][\A i \in TryIds \cap (started' \ started) :
        (i \in failed') = (IF i \in Readers
                           THEN (started \ (failed \cup released)) \cap Writers # {}
                           ELSE started \ (failed \cup released) # {})]_queue
Complete == <>(exited \cup failed = Ids)

\* Compare each handoff with the policy using logical holders rather
\* than the implementation counters. A non-last release selects nobody.
Policy ==
    [][\A i \in released' \ released :
         LET selected == admitted' \ admitted
         IN IF Holding # {i} THEN selected = {}
            ELSE IF writers # <<>> /\ (Fault # "readerFirst" \/ readers = <<>>)
                 THEN selected = {Head(writers)}
                 ELSE selected = Members(readers)]_queue

\* Negated witness for an early reader departure within a batch.
NoSplit == \A i \in Ids : batch[i] = <<>> \/ Members(detached[i]) \cap released = {}
=============================================================================
