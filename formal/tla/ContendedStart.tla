-------------------------- MODULE ContendedStart --------------------------
\* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
EXTENDS GateTransitions

\* Request 1 owns the gate. A conflicting request 2 starts on another thread.
\* Allow a hypothetical implementation to park that caller until release.
\* This tests the information in the event projection, not real library behavior.
VARIABLE caller

\* Track caller state separately from callback delivery.
state == <<paper, caller>>

\* Establish contention before the second call.
Setup ==
    /\ UNCHANGED caller
    /\ (Request(1, FALSE) \/ Grant(1) \/ (1 \notin returned /\ Notify(1)))

\* Register without waiting for admission. The diagnostic variant also
\* allows a caller whose return depends on the unrelated holder releasing.
Register(allowParking) ==
    /\ 1 \in returned /\ Request(2, FALSE)
    /\ caller' \in (IF allowParking THEN {"queued","parked"} ELSE {"queued"})

\* The design permits return from queued without consulting the holder.
Return ==
    /\ caller = "queued" \/ (caller = "parked" /\ 1 \in released)
    /\ caller' = "returned" /\ UNCHANGED paper

\* Compare both variants when the original holder can release independently.
Advance ==
    \/ Setup \/ Register(TRUE) \/ Return
    \/ /\ \E i \in {1,2} :
              \/ Grant(i) \/ Notify(i)
              \/ /\ 2 \in success /\ Relinquish(i)
       /\ UNCHANGED caller

\* Freeze the holder. This isolates start from eventual release and callback
\* progress. The finite prefix ends when start returns, before gate service.
Local(allowParking) == Setup \/ Register(allowParking) \/ Return

\* Fair scheduling of the finite setup and local steps only.
LocalSpec(allowParking) ==
    /\ EmptyGate /\ caller = "new"
    /\ [][Local(allowParking)]_state /\ WF_state(Local(allowParking))

\* Design contract and negative control differ only in the parking option.
ReturnSpec == LocalSpec(FALSE)
ParkingSpec == LocalSpec(TRUE)

\* Require an actual return with the holder intact and the caller queued.
ReturnsWhileHeld == <>(caller = "returned" /\ Holding = {1} /\ Queued = {2})

\* The return step is enabled immediately after registration.
ReturnEnabled == caller = "queued" => ENABLED Return

\* Finite steps. The first client releases independently of the caller.
StartSpec ==
    /\ EmptyGate /\ caller = "new"
    /\ [][Advance]_state /\ WF_state(Advance)

\* Both complete in either variant and the caller eventually returns.
BothFinish == <>(exited = {1,2} /\ returned = {1,2} /\ caller = "returned")

\* A violation shows a parked caller invisible to the gate events.
NoParking == caller # "parked"
=============================================================================
