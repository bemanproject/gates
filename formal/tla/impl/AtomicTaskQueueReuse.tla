----------------------- MODULE AtomicTaskQueueReuse -----------------------
\* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
EXTENDS Naturals, Sequences

\* Focus on one busy interval. A holder can hand off to any new head
\* but never releases to idle. Requests 1 and 4 use the same storage.
\* The enter node can be reclaimed as soon as its callback starts.
Ids == 1..4
Null == 0
Unset == 5
Address(i) == IF i = 4 THEN 1 ELSE i

\* head and link store addresses. occupant gives the live generation
\* at each address. seen records generation only to identify witnesses:
\* the producer CAS compares addresses alone. pending is an independent
\* stack of logical request ids in successful publication order.
VARIABLES head, link, occupant, seen, published, dispatched, pending, pop, tail
vars == <<head, link, occupant, seen, published, dispatched, pending, pop, tail>>
Init ==
    /\ head = Null /\ link = [a \in 1..3 |-> Null]
    /\ occupant = [a \in 0..3 |-> Null]
    /\ seen = [i \in Ids |-> Unset]
    /\ published = {} /\ dispatched = {} /\ pending = <<>>
    /\ pop = Unset /\ tail = Null

\* Load or refresh after a failed push. The replacement cannot even
\* start until the original node has been removed and dispatched.
Observe(i) ==
    /\ i \notin published /\ (i # 4 \/ 1 \in dispatched)
    /\ seen[i] = Unset \/ Address(seen[i]) # head
    /\ seen' = [seen EXCEPT ![i] = occupant[head]]
    /\ UNCHANGED <<head, link, occupant, published, dispatched, pending, pop, tail>>

\* A successful producer stores exactly its observed address in the link.
\* In particular it never reads the observed node's old next link.
Push(i) ==
    /\ i \notin published /\ Address(seen[i]) = head
    /\ head' = Address(i)
    /\ link' = [link EXCEPT ![Address(i)] = Address(seen[i])]
    /\ occupant' = [occupant EXCEPT ![Address(i)] = i]
    /\ published' = published \cup {i}
    /\ pending' = <<i>> \o pending
    /\ UNCHANGED <<seen, dispatched, pop, tail>>

\* The sole holder reads the link before its CAS. A concurrent push
\* can force a retry. No other thread can remove the observed node.
ReadLink ==
    /\ head # Null /\ Address(pop) # head
    /\ pop' = occupant[head] /\ tail' = link[head]
    /\ UNCHANGED <<head, link, occupant, seen, published, dispatched, pending>>

\* Collapse successful handoff and callback entry. The old storage
\* becomes immediately reusable, even while producers retain its address.
Handoff ==
    /\ Address(pop) = head /\ head # Null
    /\ head' = tail /\ pop' = Unset /\ tail' = Null
    /\ dispatched' = dispatched \cup {occupant[head]}
    /\ occupant' = [occupant EXCEPT ![head] = Null]
    /\ pending' = Tail(pending)
    /\ UNCHANGED <<link, seen, published>>

Next == ReadLink \/ Handoff \/ \E i \in Ids : Observe(i) \/ Push(i)
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)

\* Compare every physical link with the logical stack after every step.
Chain ==
    /\ head = (IF pending = <<>> THEN Null ELSE Address(Head(pending)))
    /\ \A k \in DOMAIN pending :
         LET a == Address(pending[k])
         IN /\ occupant[a] = pending[k]
            /\ link[a] = (IF k = Len(pending) THEN Null ELSE Address(pending[k+1]))
StablePop == pop # Unset => occupant[Address(pop)] = pop /\ link[Address(pop)] = tail
Complete == <>(dispatched = Ids)

\* Negated witness. A producer succeeds using generation 1's address
\* when generation 4 has replaced it and now links to another waiter.
NoRecycledPush ==
    [][\A i \in published' \ published :
       ~(seen[1] = Null /\ seen[i] = 1 /\ occupant[head] = 4 /\ link[head] # Null)]_vars
=============================================================================
