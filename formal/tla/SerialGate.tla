--------------------------- MODULE SerialGate ---------------------------
\* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
EXTENDS GateTransitions

\* P4366. All requests are exclusive and either waiter may be chosen.
SerialSpec == Readers = {} /\ Policy = "any" /\ PaperSpec

\* The admission action does not test this bound.
MutualExclusion == Cardinality(Holding) <= 1

\* The snapshot is taken before acquisition, including in the handoff gap.
Snapshot ==
    [][\A i \in (success' \ success) \cup (failed' \ failed) :
        /\ (i \in immediate' <=> Outstanding = {})
        /\ (i \in failed' <=> i \in tries' /\ Outstanding # {})]_paper

\* The release set is exactly one waiter if any are waiting.
Successor ==
    [][released' # released =>
        pending' \subseteq Waiting /\ Cardinality(pending') = (IF Waiting = {} THEN 0 ELSE 1)]_paper

\* Seek both choices from the very same pair of waiting requests.
NoSecond == [][Waiting = {2,3} /\ released' # released => pending' # {2}]_paper
NoThird == [][Waiting = {2,3} /\ released' # released => pending' # {3}]_paper
=============================================================================
