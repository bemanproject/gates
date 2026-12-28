------------------------ MODULE SharedSerialGate ------------------------
\* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
EXTENDS GateTransitions

\* P4367 design model. Two readers and two writers, no fixed fairness policy.
SharedSpec == Readers = {1,2} /\ Ids = 1..4 /\ PaperSpec

\* No writer overlaps another request.
Exclusion == Compatible(Holding)

\* A useful shared policy admits concurrent readers.
NoOverlap == Cardinality(Holding) <= 1

\* A fifth client is unnecessary. To exercise a reader try while two
\* readers await admission, replace the second writer by a third reader.
ReaderTrySpec == Readers = {1,2,3} /\ Ids = 1..4 /\ PaperSpec

\* Exercise each speculative mode during a two-reader handoff.
NoReaderTry == [][Cardinality(pending) = 2 => (tries' \ tries) \cap Readers = {}]_paper
NoWriterTry == [][Cardinality(pending) = 2 => (tries' \ tries) \ Readers = {}]_paper

\* Rename same-mode clients by order of first acquisition. The policy
\* never tests identifiers. Every order of modes and speculation remains.
Canonical == (2 \in success \cup failed => 1 \in success \cup failed)
          /\ (4 \in success \cup failed => 3 \in success \cup failed)

\* A release can promise both readers together.
NoReaderBatch == \A i \in released : batch[i] # Readers
=============================================================================
