---------------------------- MODULE GateTransitions ----------------------------
\* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
EXTENDS GateProtocol

\* Readers fixes the mode of each request. Policy controls competition
\* between readers and writers. Fault = "double" breaks serial exclusion.
CONSTANTS Readers, Policy

\* immediate remembers the decision at acquisition. A release promises
\* admission separately through pending. tries records speculative calls.
VARIABLES immediate, tries

\* State shared by both paper models.
paper == <<vars, immediate, tries>>

\* Nobody has acquired or been promised a reservation.
EmptyGate == Init /\ immediate = {} /\ tries = {}

\* A successful immediate call retains its place until admitted.
Promised == (immediate \ admitted) \cup pending

\* Admissions already owed consume capacity even before the callback runs.
Reserved == Holding \cup Promised

\* Only requests without a promise compete for the next handoff.
Queued == Waiting \ Promised

\* A sole writer or any number of readers can own the gate.
Compatible(s) == Cardinality(s) <= 1 \/ s \subseteq Readers

\* A waiting writer bars new readers only under writer preference.
\* A new reader may be promised during a batch, but must await its end.
Eligible(i) ==
    \/ Outstanding = {}
    \/ /\ i \in Readers /\ Reserved \subseteq Readers
       /\ (Policy # "writers" \/ Queued \ Readers = {})
    \/ Fault = "double"

\* Decide eligibility once, before acquisition, for both kinds of call.
Request(i, speculate) ==
    /\ Acquire(i)
    /\ (i \in success' <=> (~speculate \/ Eligible(i)))
    /\ immediate' = (IF Eligible(i) THEN immediate \cup {i} ELSE immediate)
    /\ tries' = (IF speculate THEN tries \cup {i} ELSE tries)

\* Admit only promised requests. Admit enforces the uninterrupted batch.
Grant(i) == i \in Promised /\ Admit(i) /\ UNCHANGED <<immediate, tries>>

\* Last owner selects one writer or a group of readers. When an owner
\* remains, these example policies leave queued work for a later release.
Select(i, p) ==
    IF Reserved \ {i} # {} \/ Queued = {} THEN p = {}
    ELSE /\ p \subseteq Queued /\ p # {} /\ Compatible(p)
         /\ (Policy = "writers" /\ Queued \ Readers # {} => p \cap Readers = {})
         /\ (Policy = "readers" /\ Queued \cap Readers # {} => p = Queued \cap Readers)

\* Start exit and perform release together. The callback may still be active.
Relinquish(i) == Release(i) /\ Select(i, pending') /\ UNCHANGED <<immediate, tries>>

\* Enter, return, exit delivery or busy_error delivery.
Notify(i) == Deliver(i) /\ UNCHANGED <<immediate, tries>>

\* Each connection starts at most once. It may also remain unstarted.
PaperNext ==
    \E i \in Ids :
        \/ \E speculative \in BOOLEAN : Request(i, speculative)
        \/ Grant(i) \/ Relinquish(i) \/ Notify(i)

\* Assume service for enabled internal actions and that clients eventually
\* start exit and return. No fairness assumption chooses a particular waiter.
PaperSpec ==
    /\ EmptyGate /\ [][PaperNext]_paper
    /\ \A i \in Ids : WF_paper(Grant(i)) /\ WF_paper(Relinquish(i)) /\ WF_paper(Notify(i))

\* With single-use identifiers, eventual permanent settlement covers admission,
\* release, value callback return and exit or error delivery in one temporal check.
Settles == <>[](success = admitted /\ admitted = released /\ returned = admitted
                /\ exited = released /\ errors = failed)

\* Successful immediate calls and the batch are distinct parts of Waiting.
Reservations ==
    /\ Promised \subseteq Waiting /\ pending \cap immediate = {}
    /\ Compatible(Reserved)
    /\ (Outstanding # {} => Reserved # {})

\* Ordinary calls always succeed. Only an immediately eligible try succeeds.
Outcomes ==
    /\ failed \subseteq tries /\ immediate \subseteq success
    /\ tries \cap success \subseteq immediate
    /\ errors \subseteq failed

\* A failed speculation changes no reservation, queue or promise.
FailedTry ==
    [][failed' # failed => UNCHANGED <<Holding, Waiting, Outstanding, Promised>>]_paper

\* Destruction is a terminal observation at any prefix. Do not schedule
\* another operation after observing it. Pending callbacks alone do not count.
Terminates == Queued # {} \/ Reserved # {}

\* The terminal observation agrees with the wording's outstanding requests.
Destruction == Terminates <=> Outstanding # {}

\* Witnesses use deliberately negated reachability checks.
\* A failed try while a selected request is awaiting admission.
NoGapTry == [][pending # {} => failed' = failed]_paper

\* All four combinations of speculation and eligibility are exercised separately.
NoBusyOrdinary == Queued = {}
NoFreeOrdinary == immediate \ tries = {}
NoFreeTry == immediate \cap tries = {}
NoBusyTry == failed = {}

\* Nonempty before the first admission and empty before exit delivery.
NoPendingAdmission == ~(Terminates /\ admitted = {})
NoPendingExit == ~(~Terminates /\ released \ exited # {})
=============================================================================
