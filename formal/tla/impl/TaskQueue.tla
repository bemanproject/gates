----------------------------- MODULE TaskQueue -----------------------------
\* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
EXTENDS Naturals, Sequences, FiniteSets

\* Original split head/count queue, retained as a negative control. Each id denotes a distinct node used once, by one caller.
\* TryIds bypass the intrusive list. Fault selects a diagnostic mutation.
CONSTANTS N, TryIds, Fault
Ids == 1..N
None == 0

\* stack is the head_ chain, newest first. prior[i] is the publisher's CAS
\* expectation. published and counted record the two independent atomic steps.
\* A counted caller may already have had its own callback run on another thread.
VARIABLES stack, prior, started, published, counted, count,
          popper, handing, old, target, successor, duplicate,
          admitted, entered, returned, released, exited, failed, finished

\* At most one pop is in flight. Its owner is an enqueue or a release call.
\* old is the observed head; None means the pop still needs its load.
dispatch == <<popper, handing, old>>

\* target records the inline callback owed by a zero-to-one increment.
\* successor records the callback owed before a releasing job's exit delivery.
callbacks == <<target, successor, duplicate, admitted, entered, returned,
               released, exited, failed, finished>>

\* The queue and all per-call state.
queue == <<stack, prior, started, published, counted, count, dispatch, callbacks>>

\* No node has been used. Value zero cannot name a real request.
Blank == [i \in Ids |-> None]
Init ==
    /\ stack = <<>> /\ prior = Blank /\ count = 0
    /\ started = {} /\ published = {} /\ counted = {}
    /\ popper = None /\ handing = FALSE /\ old = None
    /\ target = Blank /\ successor = Blank /\ duplicate = FALSE
    /\ admitted = {} /\ entered = {} /\ returned = {}
    /\ released = {} /\ exited = {} /\ failed = {} /\ finished = {}

\* Read the stack top, with zero representing nullptr.
Top == IF stack = <<>> THEN None ELSE Head(stack)

\* enqueue loads head_ into t->next_. A failed CAS refreshes it in Push.
Load(i) ==
    /\ i \notin started \cup TryIds
    /\ started' = started \cup {i}
    /\ prior' = [prior EXCEPT ![i] = Top]
    /\ UNCHANGED <<stack, published, counted, count, dispatch, callbacks>>

\* Weak CAS. Spurious failures stutter. A successful push either retains
\* the full previous chain or, in the lost-node mutation, drops that chain.
Push(i) ==
    /\ i \in started \ (TryIds \cup published)
    /\ IF prior[i] = Top
       THEN /\ stack' = IF Fault = "lost" THEN <<i>> ELSE <<i>> \o stack
            /\ published' = published \cup {i}
            /\ prior' = [prior EXCEPT ![i] = None]
       ELSE /\ prior' = [prior EXCEPT ![i] = Top]
            /\ UNCHANGED <<stack, published>>
    /\ UNCHANGED <<started, counted, count, dispatch, callbacks>>

\* A zero-to-one increment delegates one pop to the incrementing caller.
\* Deliberately do not require i to still be linked, admitted or even live.
Increment(i) ==
    /\ i \in published \ counted
    /\ ~(Fault = "pause" /\ i = 1)
    /\ counted' = counted \cup {i} /\ count' = count + 1
    /\ IF count = 0 THEN popper' = i /\ handing' = FALSE /\ old' = None
                    ELSE UNCHANGED dispatch
    /\ UNCHANGED <<started, prior, stack, published, callbacks>>

\* try_enqueue uses one strong CAS. Success reserves the caller's own
\* request. Failure invokes the busy receiver and returns in the same step.
Try(i) ==
    /\ i \in TryIds \ started
    /\ started' = started \cup {i}
    /\ IF count = 0
       THEN /\ count' = 1 /\ admitted' = admitted \cup {i}
            /\ target' = [target EXCEPT ![i] = i]
            /\ UNCHANGED <<failed, finished>>
       ELSE /\ failed' = failed \cup {i} /\ finished' = finished \cup {i}
            /\ UNCHANGED <<count, admitted, target>>
    /\ UNCHANGED <<stack, prior, published, counted, dispatch, successor,
                   duplicate, entered, returned, released, exited>>

\* release decrements count_. A previous count above one requires a pop.
\* A client may start exit before its enter callback returns.
Release(i) ==
    /\ i \in entered \ released
    /\ count' = count - 1 /\ released' = released \cup {i}
    /\ IF count > 1 THEN popper' = i /\ handing' = TRUE /\ old' = None
                    ELSE UNCHANGED dispatch
    /\ UNCHANGED <<started, prior, stack, published, counted, target, successor,
                   duplicate, admitted, entered, returned, exited, failed, finished>>

\* The successful pop CAS detaches one node. Only this consumer removes
\* nodes, so if old still matches, the tail it read cannot have changed.
\* A mismatched CAS reloads old. A null result retries by stuttering.
Pop ==
    /\ popper # None /\ Fault # "stall"
    /\ IF old = None \/ old # Top
       THEN /\ old' = Top /\ UNCHANGED <<popper, handing, stack, target,
                                         successor, admitted, duplicate>>
       ELSE /\ stack' = IF Fault = "duplicate" THEN stack ELSE Tail(stack)
            /\ duplicate' = (duplicate \/ old \in admitted)
            /\ admitted' = admitted \cup {old}
            /\ IF handing
               THEN successor' = [successor EXCEPT ![popper] = old] /\ UNCHANGED target
               ELSE target' = [target EXCEPT ![popper] = old] /\ UNCHANGED successor
            /\ popper' = None /\ handing' = FALSE /\ old' = None
    /\ UNCHANGED <<started, prior, published, counted, count, entered, returned,
                   released, exited, failed, finished>>

\* Abstract queue_drain at its callback boundary. Track invocation and
\* return separately. Thread-local deferral and storage lifetimes are omitted.
Callback(i) ==
    /\ \/ /\ i \in admitted \ entered /\ entered' = entered \cup {i}
          /\ UNCHANGED <<returned, exited>>
       \/ /\ i \in entered \ returned /\ returned' = returned \cup {i}
          /\ UNCHANGED <<entered, exited>>
       \/ /\ i \in released \ exited /\ ~(handing /\ popper = i)
          /\ successor[i] = None \/ successor[i] \in returned
          /\ exited' = exited \cup {i} /\ UNCHANGED <<entered, returned>>
    /\ UNCHANGED <<stack, prior, started, published, counted, count, dispatch,
                   target, successor, duplicate, admitted, released, failed, finished>>

\* An enqueue caller returns after any inline dispatch it was responsible
\* for. A later handoff on behalf of the same id is a separate call.
Return(i) ==
    /\ i \in (counted \cup (TryIds \cap admitted)) \ finished
    /\ ~(~handing /\ popper = i)
    /\ target[i] = None \/ target[i] \in returned
    /\ finished' = finished \cup {i}
    /\ UNCHANGED <<stack, prior, started, published, counted, count, dispatch,
                   target, successor, duplicate, admitted, entered, returned,
                   released, exited, failed>>

\* No abstract guard suppresses a concrete transition.
Next == Pop \/ \E i \in Ids :
    Load(i) \/ Push(i) \/ Increment(i) \/ Try(i) \/ Release(i) \/ Callback(i) \/ Return(i)

\* Each call is single-use. Head changes and CAS mismatches are bounded,
\* so weak fairness excludes endless spurious failure or ignored client work.
Spec == Init /\ [][Next]_queue /\ WF_queue(Next)

\* Concrete list membership and active reservations.
Linked == {stack[k] : k \in DOMAIN stack}
Holding == admitted \ released

\* Each published node is on the list or has been detached exactly once.
Conservation ==
    /\ published = Linked \cup (admitted \ TryIds)
    /\ Linked \cap admitted = {} /\ Cardinality(Linked) = Len(stack)
    /\ counted \subseteq published /\ failed \cap admitted = {}

\* Every increment or successful try adds one token, every release consumes
\* one. Published requests missing an increment account for the difference.
Accounting ==
    /\ count = Cardinality(counted \cup (TryIds \cap admitted)) - Cardinality(released)
    /\ count + Cardinality(published \ counted) = Len(stack) + Cardinality(Holding)

\* Exactly one holder or one pending pop owns a positive count.
Exclusive ==
    Cardinality(Holding) + (IF popper = None THEN 0 ELSE 1) = (IF count = 0 THEN 0 ELSE 1)

\* A required pop always has a node. Every callback has a single owner.
PopReady == popper # None => stack # <<>>
UniquePop == ~duplicate
CallbackOrder ==
    /\ returned \subseteq entered /\ entered \subseteq admitted
    /\ exited \subseteq released /\ released \subseteq entered
    /\ \A i \in exited : successor[i] = None \/ successor[i] \in returned

\* Eventual delivery and return for all calls in this finite workload.
Complete == <>(finished = Ids /\ returned = Ids \ failed /\ exited = Ids \ failed)

\* Negated witness. A node may be popped even before its own increment.
NoEarlyPop == (published \ counted) \cap admitted = {}

\* A completed ordinary start without a release is necessarily outstanding.
\* A later try must not succeed while such a request is still outstanding.
Known == (finished \ failed) \ released
TrySnapshot == [][(admitted' \ admitted) \cap TryIds # {} => Known = {}]_queue
=============================================================================
