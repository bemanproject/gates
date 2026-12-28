--------------------------- MODULE GateProtocol ---------------------------
\* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
EXTENDS Naturals, FiniteSets

\* One gate with no fixed admission policy. A connection need never start.
\* Fault = "none" uses the common protocol. Other settings relax one rule or the service assumption.
CONSTANT Fault

\* The three connections. Each can issue at most one acquisition request.
Ids == 1..3

\* success and failed record the two possible acquisition outcomes.
\* admitted and released record reservations granted and relinquished, respectively.
\* entered and returned record the start and return of successful enter callbacks.
\* errors and exited record delivery of enter errors and successful exit completions.
\* batch[i] records all successors selected by the release of i.
\* pending contains the selected successors still awaiting admission.
\* duplicate and interrupted remember a repeated admission or an admission outside a pending batch.
\* interleaved records whether an acquisition occurred while a batch was pending.
VARIABLES success, failed, admitted, released, entered, returned, exited,
          errors, batch, pending, duplicate, interrupted, interleaved

\* The gate state, including the event sets and three diagnostic flags.
vars == <<success, failed, admitted, released, entered, returned, exited,
          errors, batch, pending, duplicate, interrupted, interleaved>>

\* Successful requests awaiting admission, including any already selected for handoff.
Waiting == success \ admitted

\* Requests with a reservation, even if their enter callback has yet to run.
Holding == admitted \ released

\* Successful requests that have yet to release. Pending exit delivery alone does not count.
Outstanding == success \ released

\* All connections are unstarted. The gate has no reservations or pending callbacks.
Init ==
    /\ success = {} /\ failed = {} /\ admitted = {} /\ released = {}
    /\ entered = {} /\ returned = {} /\ exited = {} /\ errors = {}
    /\ batch = [i \in Ids |-> {}] /\ pending = {}
    /\ duplicate = FALSE /\ interrupted = FALSE /\ interleaved = FALSE

\* GATE-ACQUIRE records success or failure for a fresh request, even during a handoff.
Acquire(i) ==
    /\ i \notin success \cup failed
    /\ \/ /\ success' = success \cup {i} /\ UNCHANGED failed
       \/ /\ failed' = failed \cup {i} /\ UNCHANGED success
    /\ interleaved' = (interleaved \/ pending # {})
    /\ UNCHANGED <<admitted, released, entered, returned, exited, errors,
                   batch, pending, duplicate, interrupted>>

\* GATE-ADMIT grants a reservation. During a handoff only selected waiters may enter.
\* "duplicate" also permits readmitting a holder. "interrupt" permits an unrelated admission.
Admit(i) ==
    /\ i \in Waiting \/ (Fault = "duplicate" /\ i \in Holding /\ ~duplicate)
    /\ pending = {} \/ i \in pending \/ Fault = "interrupt"
    /\ admitted' = admitted \cup {i}
    /\ duplicate' = (duplicate \/ i \in admitted)
    /\ interrupted' = (interrupted \/ (pending # {} /\ i \notin pending))
    /\ pending' = pending \ {i}
    /\ UNCHANGED <<success, failed, released, entered, returned, exited,
                   errors, batch, interleaved>>

\* GATE-RELEASE ends a reservation and selects any subset of waiters, possibly none.
\* The enter callback must have begun but need not have returned. All earlier handoffs must have
\* finished admitting their successors. "release" also permits release before admission.
Release(i) ==
    /\ pending = {}
    /\ i \in (entered \ released) \/ (Fault = "release" /\ i \in Waiting \ released)
    /\ released' = released \cup {i}
    /\ pending' \in SUBSET Waiting
    /\ batch' = [batch EXCEPT ![i] = pending']
    /\ UNCHANGED <<success, failed, admitted, entered, returned, exited,
                   errors, duplicate, interrupted, interleaved>>

\* Advances one callback for i. A failed request receives an error. A successful enter callback
\* can begin once its whole batch is admitted and can return in a separate step.
\* Exit delivery waits for all selected callbacks to return unless Fault = "early".
Deliver(i) ==
    /\ \/ /\ i \in failed \ errors
          /\ errors' = errors \cup {i}
          /\ UNCHANGED <<entered, returned, exited>>
       \/ /\ i \in admitted \ entered
          /\ \A j \in released : i \in batch[j] => batch[j] \subseteq admitted
          /\ entered' = entered \cup {i}
          /\ UNCHANGED <<errors, returned, exited>>
       \/ /\ i \in entered \ returned
          /\ returned' = returned \cup {i}
          /\ UNCHANGED <<errors, entered, exited>>
       \/ /\ i \in released \ exited
          /\ batch[i] \subseteq returned \/ Fault = "early"
          /\ exited' = exited \cup {i}
          /\ UNCHANGED <<errors, entered, returned>>
    /\ UNCHANGED <<success, failed, admitted, released, batch, pending,
                   duplicate, interrupted, interleaved>>

\* One admission, release or callback step for any eligible request.
Service == \E i \in Ids : Admit(i) \/ Release(i) \/ Deliver(i)

\* Either services an existing request or starts a fresh one.
Next == Service \/ \E i \in Ids : Acquire(i)

\* If service stays enabled, some service step eventually occurs, except in the "stall" scenario.
\* This weak fairness applies to Service as a whole. Each single-use request has finitely many steps.
Spec == Init /\ [][Next]_vars /\ (Fault # "stall" => WF_vars(Service))

\* No request has received a second admission.
UniqueAdmission == ~duplicate

\* Every released request has begun its enter callback.
ReleaseOrder == released \subseteq entered

\* No outside admission has interrupted a pending handoff.
HandoffOrder == ~interrupted

\* All enter callbacks selected by a release have returned by the time its exit completion is delivered.
ExitOrder == \A i \in exited : batch[i] \subseteq returned

\* Event records agree with acquisition outcomes. Waiters and holders partition the outstanding requests.
\* A release excludes its own request and every selected but unadmitted successor remains pending.
Accounting ==
    /\ admitted \subseteq success /\ success \cap failed = {}
    /\ entered \subseteq admitted /\ returned \subseteq entered
    /\ errors \subseteq failed /\ exited \subseteq released
    /\ pending \subseteq Waiting
    /\ Outstanding = Waiting \cup Holding /\ Waiting \cap Holding = {}
    /\ \A i \in released : i \notin batch[i] /\ batch[i] \ admitted \subseteq pending

\* Every successful acquisition eventually leads to admission.
Admission == \A i \in Ids : (i \in success) ~> (i \in admitted)

\* Every admitted request eventually releases its reservation.
ReleaseProgress == \A i \in Ids : (i \in admitted) ~> (i \in released)

\* Every admission eventually leads to a callback return, every release to exit delivery and every failure to an error.
Delivery ==
    \A i \in Ids :
        /\ (i \in admitted) ~> (i \in returned)
        /\ (i \in released) ~> (i \in exited)
        /\ (i \in failed) ~> (i \in errors)

\* The remaining checks deliberately negate reachability. TLC reports a witness by violating each check.
\* No state combines a delivered error, a reservation awaiting its callback and an unstarted connection.
NoMixedPrefix ==
    ~(errors # {} /\ admitted \ entered # {} /\ Ids \ (success \cup failed) # {})

\* No release selects two or more successors.
NoBatch == \A i \in released : Cardinality(batch[i]) < 2

\* No acquisition occurs while a handoff awaits admission of a successor.
NoIntervention == ~interleaved

\* Every release follows the return of its own enter callback.
NoNestedExit == released \subseteq returned
=============================================================================
