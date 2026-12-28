----------------------------- MODULE GateOrder -----------------------------
\* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
EXTENDS GateTransitions

\* Keep the HB projection separate from callback scheduling. Each job's
\* work is after admission and before release. Only the next admission gets
\* the direct edge from each release (G14). "batch" adds edges from a
\* release to all its selected successors as a candidate extra assumption.
\* "conflict" adds all earlier conflicting releases.
CONSTANT Edges

\* fresh contains releases since the previous admission. ancestors[j] is
\* the transitive set of earlier jobs ordered before j's work.
VARIABLES fresh, ancestors

\* Include provenance of every HB path in the TLC trace.
orderState == <<paper, fresh, ancestors>>

\* Initially no cross-request edges exist.
OrderInit == EmptyGate /\ fresh = {} /\ ancestors = [i \in Ids |-> {}]

\* Sources of direct synchronization at admission of j.
Sources(j) ==
    fresh \cup CASE Edges = "batch" -> {i \in released : j \in batch[i]}
               [] Edges = "conflict" -> {i \in released : ~({i,j} \subseteq Readers)}
               [] OTHER -> {}

\* Compute closure incrementally. Every source has already released.
OrderStep ==
    \E i \in Ids :
        \/ /\ Request(i, FALSE) /\ UNCHANGED <<fresh, ancestors>>
        \/ /\ Grant(i) /\ fresh' = {}
           /\ ancestors' = [ancestors EXCEPT ![i] =
                Sources(i) \cup UNION {ancestors[j] : j \in Sources(i)}]
        \/ /\ i \notin entered /\ Notify(i) /\ UNCHANGED <<fresh, ancestors>>
        \/ /\ Relinquish(i) /\ fresh' = fresh \cup {i} /\ UNCHANGED ancestors

\* Observe prefixes through release. Return and exit delivery add no modeled edges.
OrderSpec == OrderInit /\ [][OrderStep]_orderState

\* Every conflicting pair is ordered in one direction by the modeled paths.
Ordered ==
    \A i,j \in admitted :
        i # j /\ ~({i,j} \subseteq Readers) =>
            i \in ancestors[j] \/ j \in ancestors[i]

\* In particular, both readers selected by one writer must see that writer.
BatchOrdered ==
    \A w \in released \ Readers :
        \A r \in batch[w] \cap admitted : w \in ancestors[r]

\* Restrict fan-in checks to executions where writers follow both readers.
ReadersFirst == admitted \ Readers = {} \/ Readers \subseteq released

\* Nonvacuity check for the reader-to-writer direction.
NoFanIn == ~(Readers \subseteq released /\ admitted \ Readers # {})

\* Check fan-in, including a reader release followed by another reader admission.
WritersSeeReaders ==
    \A w \in admitted \ Readers :
        \A r \in Readers \cap released : w \in ancestors[r] \/ r \in ancestors[w]
=============================================================================
