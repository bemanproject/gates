# What the formal checks establish

<!-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception -->

## General gates

### Deadlock freedom

#### Nonblocking gates and clients

**Theorem.** If initially no thread is blocked and neither gate nor client steps introduce
thread waits, the composition stays free of [C++ deadlock][deadlock]. Inline receivers count
as client code. [Lean — `preservesNonBlocking` and `nonBlockingDeadlockFree`][deadlock-proofs]

#### Clients that can block

In plain terms, if an application is deadlock-free, adding a gate keeps it deadlock-free
provided the gate only restricts what the application can do and leaves each group of
blocked threads at least one way out.

**Theorem — Preserving escape routes.** A gate preserves deadlock freedom if each gated
execution maps to a permitted application execution, every blocked wait is accounted for,
and **each group of blocked threads keeps at least one way out**. A way out lets one member
unblock without anyone in the group first getting past their wait. The member and the way
out can change. [Lean — `restrictionDeadlockFree`][deadlock-proofs]

For a nonblocking gate, it also suffices to match blocked waits at client steps, keep gate
steps invisible to the reference application and preserve every original way to unblock
without adding required threads. [Lean — `preservesDeadlockFreedom`][deadlock-proofs]

**Counterexample — All receivers return, yet the application deadlocks.** A driver starts B,
queues a wait for Y, then releases A. B queues a signal for X. A separate thread waits for X
before signaling Y. One FIFO worker executes both queued jobs outside receiver code.

- **B posts synchronously.** The worker signals X before waiting for Y.
  [`ThreadSafety` and `Finished` hold](../formal/tla/FifoReference.cfg).
- **B posts after A releases.** The worker waits for Y before it can signal X.
  [`AllReturned` holds](../formal/tla/FifoGated.cfg), yet [`SafeAfterReturn` fails](../formal/tla/FifoDeadlock.cfg).

The [FIFO model][fifo] changes an ordering guarantee. If B could already post asynchronously,
the reference application could have the same deadlock.

#### Blocking inside a handoff

**Theorem — Receiver independence.** A receiver cannot participate in a deadlock if each
wait has a route whose dependencies recursively lead to runnable threads or require no
threads. For system-wide freedom, each other wait needs one route depending only on such
receivers or lower-ranked threads. This requires no eventual return or fairness.
[Lean — `receiverIndependence`][deadlock-proofs]

**Counterexample — A receiver never returns.** In the [handoff model][handoff], A signals X
on exit delivery. C waits for X before signaling Y. B starts exit inside its enter callback
and waits for Y in its exit receiver. If A hands off to B inline, A cannot signal X until
B's enter callback returns.

- **Inline handoff with blocking waits.** [`GateNeverBlocks` and `BothReleased` hold](../formal/tla/HandoffRelease.cfg),
  yet [`ThreadSafety`](../formal/tla/HandoffInline.cfg) and [`Delivery`](../formal/tla/HandoffDelivery.cfg) fail.
- **Three ways to break the cycle.** `ThreadSafety` and `ClientsFinish` hold with
  [independent delivery](../formal/tla/HandoffIndependent.cfg), [B's exit deferred to another worker](../formal/tla/HandoffDeferred.cfg)
  or [asynchronous waits](../formal/tla/HandoffAsync.cfg).

A's exit completion is never invoked. This trace omits the eventual completion requirement
of [exec.async.ops] and illustrates the limits of reservation progress alone.

#### Reservation cycles

**Theorem.** In any nonempty group of outstanding requests, some request can release
without waiting for a prior release by a group member. This follows from eventual release ([exec.gates.general] ¶10).
For finitely many successful requests, the [service assumptions](#progress) suffice.
[Lean — `noReservationCycle` and `noReservationCycleOfFiniteService`][deadlock-proofs]

#### Circular dependencies with and without blocking

A holds a reservation until B finishes. B needs that reservation to run. Only A can release it.

- **A suspends** and frees its thread. [Neither operation finishes](../formal/tla/DependencyAsync.cfg),
  but no thread deadlocks.
- **A blocks its thread.** [`ThreadSafety` fails](../formal/tla/DependencySyncBusy.cfg) even while
  another thread continues to run.

**Deadlock freedom alone does not guarantee application progress.** Both [`Dependencies` runs][tla-dependencies]
deliberately allow A to violate the client's obligation to start its exit.

### Safety

**Theorem — Preservation of application safety.** A gate preserves any safety property proved for
the application if every observable execution with the gate is permitted by the application model.
This includes callback order and the effects of failed acquisitions.
[Lean proof — `preservesSafety`][composition]

**Theorem — Restricted concurrency.** A restriction on gate holders also holds for executing work
if work stays within its reservation and the restriction holds for every subset of holders.
The client must be safe in every permitted order.
[Lean proof — `protectedWork` and `restrictedSafety`][composition]

**Model check — Exclusive access preserves both increments.** In the
[counter model](../formal/tla/ApplicationNormal.cfg), two jobs increment zero to two
in either order (`Correct`, `Progress`). With two holders, both jobs can read zero and write one.
[TLC counterexample — `Correct`](../formal/tla/ApplicationOverlap.cfg)

**Invariant — Request conservation.** In every legal gate history, each successful request is
waiting, holding a reservation or released. These categories are mutually exclusive.
A failed request is never admitted or released.
[Lean proof — `partition` and `failed`][protocol]

**Invariant — Handoff ordering.** Until all selected successors are admitted, no other admission
or release can intervene. Their enter callbacks return before the releasing operation delivers
its exit completion. These results assume the common protocol rules.
[Lean proof — `uninterrupted` and `exitOrder`][protocol]

### Progress

**Theorem — Finite handoff completion.** If each selected enter receiver is invoked and
returns, there is a prefix by which all of them have returned. If the gate then delivers
the releasing request's exit completion and its receiver returns, the entire handoff is
finished. These assumptions concern only this batch and its releasing request.
[Lean — `handoffCompletes`][deadlock-proofs]

**Theorem — System-wide progress.** Whenever requests are outstanding, some request eventually
releases its reservation, even with continuing arrivals. [Lean proof — `systemProgress`][progress]

The proof has three assumptions.

- If requests are waiting and nobody holds the gate, the gate eventually admits someone.
- Admitted work eventually runs and starts its exit.
- The gate eventually processes each release.

**Theorem — Individual progress without fair selection.** Under the same assumptions, once successful
acquisitions stop, every successful request eventually releases. Each release reduces the remaining
count by one. Exit completion additionally requires eventual callback delivery.
[Lean proof — `drains` and `individual`][progress]

**Model check — All three requests finish under fair service.** In the
[protocol model](../formal/tla/GateProtocol.cfg), each successful request is admitted
and released, and every completion is delivered, regardless of waiter selection.
[`Admission`, `ReleaseProgress` and `Delivery`][gate-protocol] hold for single-use requests.
If enabled service can be postponed
forever, [`Admission` can fail](../formal/tla/ProtocolStall.cfg).

**Counterexample — Livelock.** Every job finishes and starts another. The scheduler keeps running
work, but the application never reports an answer.
[TLC counterexample — `Progress`](../formal/tla/DependencyRegenerate.cfg)

### Correctness

**Theorem — Eventual correct output.** Under the individual progress and delivery assumptions,
a correct answer eventually appears if a successful request produces output after exit delivery
and the application can only produce correct answers. [Lean proof — `correctness`][correctness]

**Counterexample.** The gate can be empty while the final callback remains pending forever
([`Delivery`](../formal/tla/ApplicationDelay.cfg)). Ignoring a failed try can also lose the answer
([`Progress`](../formal/tla/ApplicationIgnore.cfg)). Queuing an ordinary request after failure restores
[`Progress`](../formal/tla/ApplicationFallback.cfg) in the [`Application` model][application].

### Other results

- [Lean — `workOrder`][protocol] derives ordering between jobs given a synchronization edge.
- [Lean — `noBlocking` and `ranked`][dependencies] exclude deadlock with no blocked threads
  or when each wait has a route requiring only lower-ranked threads.
- [Lean — `reflectDeadlock`][deadlock-proofs] transfers a deadlocked group to the reference
  application when waits and ways to unblock are preserved.
- [Lean — `outsideClosedGroup`][deadlock-proofs] excludes a thread with an independent route
  from any closed group of blocked threads.
- [Lean — `routesPreserveEscapes`][deadlock-proofs] derives group escape preservation from
  wait inclusion and preservation of every route.
- [TLC — `EmptyAtDeadlock`][handoff] checks that any deadlock in this example follows both releases.
- [Lean — `noOperationCycle`][dependencies] excludes operation cycles when each dependency strictly decreases rank.
- [Lean — `reachesGoal`][progress] proves that a goal is eventually reached if a well-founded measure
  eventually decreases whenever the goal remains unmet.
- [TLC — `UniqueAdmission`, `ReleaseOrder`, `HandoffOrder` and `ExitOrder`][gate-protocol] detect duplicate
  admission, premature release, interrupted handoff and early exit delivery, respectively.
- TLC counterexamples to [`NoBatch`, `NoIntervention` and `NoNestedExit`][gate-protocol] show that
  a two-request handoff, acquisition during handoff and exit inside an enter callback are reachable.
- [TLC — `ThreadSafety` and `Progress`](../formal/tla/DependencyAlternative.cfg) hold when an independent
  completion can break the wait. TLC's [`CHECK_DEADLOCK` option](../formal/tla/DependencyTerminal.cfg) flags
  successful termination because no next step exists, even though `ThreadSafety` holds.

## Serial gate

**Theorem — Mutual exclusion.** At most one request holds the gate or has been promised
admission. Protected work cannot overlap if clients stay within their reservations.
[Lean — `mutualExclusion` and `nonOverlap`][serial-proof]
[TLC — `MutualExclusion`](../formal/tla/SerialGate.cfg) fails when [double admission is enabled](../formal/tla/SerialGateDoubleAdmit.cfg).

**Theorem — A try cannot steal a handoff.** The gate decides at acquisition. Even after
the previous holder releases, a selected waiter keeps the gate nonempty until admitted.
[Lean — `acquisition`, `gap` and `gapWitness`][serial-proof]
[TLC witness — `NoGapTry`](../formal/tla/SerialGateGapTry.cfg)

- **Empty gate.** Both [`acquire()`](../formal/tla/SerialGateFreeOrdinary.cfg) and
  [`try_acquire()`](../formal/tla/SerialGateFreeTry.cfg) get immediate admission.
- **Nonempty gate.** [`acquire()` waits for admission](../formal/tla/SerialGateBusyOrdinary.cfg).
  [`try_acquire()` delivers `busy_error`](../formal/tla/SerialGateBusyTry.cfg).

A release selects exactly one waiter if any exist. [Lean — `successor`][serial-proof]
TLC can select [request 2](../formal/tla/SerialGateSecond.cfg) or [request 3](../formal/tla/SerialGateThird.cfg)
from the same pair. FIFO order is optional.

### Synchronization

The selected successor is the next admission. The synchronization edge in
[exec.gates.general] ¶14 therefore orders successive owners' work.
[Lean — `nextAdmission` and `handoffOrder`][serial-proof]
[TLC — `Ordered`](../formal/tla/SerialOrder.cfg)

### Progress and deadlock

**Theorem — Finite submissions drain.** A busy gate has a holder or owes an admission.
Assume promised admissions run, enter callbacks run and return, clients start exit, and
releases and ready exit completions execute. Every successful request then completes
without fair waiter selection. [Lean — `invariant`, `service`, `exitDelivery` and `completes`][transition-proof]

**Counterexample — Starvation under continuous arrivals (accepted).** TLC checks the selection
rule alone, without assuming eventual admission. Each release selects a waiter, yet
[one request waits forever](../formal/tla/SerialStarvation.cfg) (`WriterAdmitted` fails).
[exec.gates.general] ¶10 rules out starvation by requiring eventual admission for every successful acquisition.

**Design guarantee — A queued acquisition frees the caller.** With fair scheduling,
`start` registers the ordinary request and returns even if the current holder never
releases. The request remains queued. [Lean — `register`, `canRegister` and `startReturns`][transition-proof]
TLC checks [a queued acquisition](../formal/tla/SerialStartReturns.cfg).

The model makes return an unconditional step after registration. [exec.gates.general] ¶9.2
orders the acquisition steps, and [exec.gates.serial] ¶6.1.3 gives the contended
after-acquire step no effects. Neither explicitly states this return guarantee.
The test freezes the holder through return, setting aside ¶10's eventual release.
[Parking the caller](../formal/tla/SerialStartParking.cfg) [breaks `ReturnsWhileHeld`](../formal/tla/SerialStartWaits.cfg)
even though [`BothFinish` holds](../formal/tla/SerialStartFinish.cfg) when the holder releases independently.
The check isolates the call from receiver code and makes no lock-freedom claim.

**Nested acquisition.** Holding a reservation while requesting the same gate again or
acquiring two gates in opposite orders can violate the client's eventual-exit obligation.

- On the same gate, [suspension stalls the operation](../formal/tla/NestedSelfStall.cfg) and
  [blocking deadlocks the thread](../formal/tla/NestedSelfSync.cfg).
- With opposite gate orders, [suspension stalls both clients](../formal/tla/NestedOppositeStall.cfg)
  and [blocking deadlocks both threads](../formal/tla/NestedOppositeSync.cfg).

[Ordered acquisition](../formal/tla/NestedOrdered.cfg)
finishes in the finite example. [Lean — `orderedNesting`][gate-client] rules out acquisition
cycles under strict gate ordering. It leaves callback and scheduler dependencies open.

**Counterexample — Retry livelock.** Both clients can [get busy errors](../formal/tla/NestedRetryBusy.cfg),
[release every reservation](../formal/tla/NestedRetry.cfg) and [never finish](../formal/tla/NestedRetryStall.cfg).

### Application correctness

**Theorem — Two exclusive increments produce two.** Either order works if both increments
stay inside their reservations and reads see the preceding writes. Eventual reporting also
needs finite service, exit delivery and a continuation that submits the final ordinary request.
[Lean — `correctAnswer` and `eventuallyTwo`][gate-client]

TLC checks [`Correct` and `Reported`](../formal/tla/CounterSerial.cfg) with atomic reads and writes.
[Early reporting](../formal/tla/CounterEarly.cfg) can give a wrong answer even with mutual exclusion.

### Other results

- [Lean — `decision`, `failedTry` and `destruction`][transition-proof] cover eligibility, unchanged
  reservations on failure and termination with outstanding work. Compare [pending admission](../formal/tla/SerialGatePendingAdmission.cfg)
  and [pending exit delivery](../formal/tla/SerialGatePendingExit.cfg).
- [Lean — `validInitial`, `preserve`, `uniqueEvents`, `protectedJobs` and `batchDelivery`][transition-proof]
  cover construction, transition invariants, event uniqueness, work containment and batch service.
- [Lean — `batchReturns`][deadlock-proofs] combines individual callback returns into a finite bound.
- [Lean — `conflictsSeparate` and `orderedWork`][gate-client] separate reservation order from
  happens-before, which needs a synchronization path.
- [Lean — `exitValueTypes` and `scopeSignatures`][serial-proof] check each operation's
  exit sender type independently. The types may coincide or differ. Only `try_acquire()`
  permits `busy_error`. Enter and exit environments may differ.
- TLC checks [`Snapshot`, `Successor` and `FailedTry`](../formal/tla/SerialGate.cfg) with three requests.
- TLC witnesses for [`NotFirstOne`](../formal/tla/CounterOne.cfg) and [`NotFirstTwo`](../formal/tla/CounterTwo.cfg)
  cover both increment orders.
- `ThreadSafety` holds with asynchronous [self-acquisition](../formal/tla/NestedSelf.cfg)
  and [opposite gate orders](../formal/tla/NestedOpposite.cfg).

## Shared serial gate

**Theorem — Readers can overlap. Writers exclude everyone else.** This includes promises
made before admission. With only exclusive requests, both gates permit the same histories.
[Lean — `exclusion`, `readerOverlap` and `exclusiveOnly`][shared-proof]
[TLC witness — `NoOverlap`](../formal/tla/SharedOverlap.cfg)

**Rules inferred from P4367.** A policy can let new readers join readers. Selected waiters must fit
alongside all existing commitments. When the last holder leaves with waiters and no
promises, the gate must select someone. TLC checks `Exclusion`, `Reservations` and `Settles` under [writer preference](../formal/tla/SharedWriters.cfg)
and [reader preference](../formal/tla/SharedReaders.cfg) with two readers and two writers.
Both [reader](../formal/tla/SharedReaderTry.cfg) and [writer](../formal/tla/SharedWriterTry.cfg) tries can occur
during a two-reader handoff. The reader-try run uses three readers and one writer.

### Synchronization

**Open wording question — How does a later reader see the previous writer's effects?**
The [ordering model][order-model] tracks paths from each release to the next admission
([exec.gates.general] ¶14), plus admission through work to release. It assumes no extra
ordering from callback threads. A missing path identifies a question about those edges
alone, not a demonstrated data race.

- **Next admission only.** [`BatchOrdered` fails](../formal/tla/SharedOrder.cfg) for the
  second reader. In the other direction, [`WritersSeeReaders` holds](../formal/tla/SharedFanIn.cfg)
  when both readers precede the writer.
- **Synchronizing with every selected successor** still misses a reader that joins later.
  [`Ordered` fails](../formal/tla/SharedBatchEdges.cfg).
- **Synchronizing each admission with every earlier conflicting release** suffices in
  the model. [`Ordered` holds](../formal/tla/SharedAllEdges.cfg) under this extra assumption.

### Progress and deadlock

**Theorem — Finite submissions drain.** A busy gate has a holder or owes an admission.
Assume promised admissions run, enter callbacks run and return, clients start exit, and
releases and ready exit completions execute. Every successful request then completes
without fair waiter selection. [Lean — `invariant`, `service`, `exitDelivery` and `completes`][transition-proof]

**Counterexample — Writer starvation under continuous arrivals (accepted).** Without assuming
eventual admission, TLC finds that new readers can keep joining while
[a writer waits forever](../formal/tla/SharedStarvation.cfg) (`WriterAdmitted` fails).
[exec.gates.general] ¶10 rules out starvation by requiring eventual admission for every successful acquisition.

**Design guarantee — A queued acquisition frees the caller.** With fair scheduling,
`start` registers the ordinary request and returns even if the current holder never
releases. The request remains queued. [Lean — `register`, `canRegister` and `startReturns`][transition-proof]
TLC checks both [a writer behind a reader](../formal/tla/SharedStartReturns.cfg)
and [a reader behind a writer](../formal/tla/SharedReaderStartReturns.cfg).

The shared model adopts the same unconditional return step as the serial model.
This is a design assumption independent of reader or writer preference.
The test freezes the holder through return, setting aside ¶10's eventual release.
[Parking the caller](../formal/tla/SharedStartParking.cfg) [breaks `ReturnsWhileHeld`](../formal/tla/SharedStartWaits.cfg)
even though [`BothFinish` holds](../formal/tla/SharedStartFinish.cfg) when the holder releases independently.
The check isolates the call from receiver code and makes no lock-freedom claim.

**Nested acquisition.** Requesting exclusive access while retaining shared access can
[stall a suspended client](../formal/tla/NestedUpgradeStall.cfg) or [deadlock a blocked thread](../formal/tla/NestedUpgradeSync.cfg).
Both cases can violate the client's eventual-exit obligation. For exclusive-only nesting
and retries, see [Serial gate](#serial-gate).

### Application correctness

**Theorem — Two exclusive increments produce two.** Either order works if both increments
stay inside their reservations and reads see the preceding writes. Eventual reporting also
needs finite service, exit delivery and a continuation that submits the final ordinary request.
[Lean — `correctAnswer` and `eventuallyTwo`][gate-client]

TLC checks [`Correct` and `Reported`](../formal/tla/CounterShared.cfg) with atomic reads and writes.
[Concurrent final readers](../formal/tla/CounterConcurrent.cfg) see two. [Shared increments](../formal/tla/CounterLost.cfg)
can lose an update.

### Other results

- [Lean — `scopeSignatures`][shared-proof] covers all four acquisition functions with
  independent environments and exit types. Only speculative calls permit `busy_error`.
- [Lean — `decision`, `failedTry` and `destruction`][transition-proof] apply to both access modes.
- [Lean — `validInitial`, `preserve`, `uniqueEvents`, `protectedJobs` and `batchDelivery`][transition-proof]
  cover construction, transition invariants, event uniqueness, work containment and batch service.
- [Lean — `batchReturns`][deadlock-proofs] combines individual callback returns into a finite bound.
- [Lean — `conflictsSeparate` and `orderedWork`][gate-client] separate reservation order from
  happens-before, which needs a synchronization path.
- [`NoReaderBatch`](../formal/tla/SharedReaderBatch.cfg) and [`NoFanIn`](../formal/tla/SharedFanInWitness.cfg)
  exercise both directions of a reader/writer handoff.
- [`ThreadSafety`](../formal/tla/NestedGates.tla) holds for an [asynchronous upgrade](../formal/tla/NestedUpgrade.cfg).

## `serial_gate` implementation

### Admission and handoff

**Theorem — A try cannot bypass a handoff.** A try succeeds exactly when every
earlier successful acquisition has released. The selected waiter already holds
the reservation before its enter callback begins.
[Lean — `markerIff` and `tryDecision`](../formal/lean/Gates/AtomicTaskQueue.lean),
[`handoffReserved`](../formal/lean/Gates/TaskQueue.lean).

**Theorem — Queue decisions follow the serial gate rules.** For every finite
sequence of atomic decisions, the holder and waiters account for each successful,
unreleased request exactly once. This assumes fresh request identities and release
by the holder.
[Lean — `refines`](../formal/lean/Gates/AtomicTaskQueue.lean),
[`distinct` and `outstanding`](../formal/lean/Gates/TaskQueue.lean).

**Model check — A try cannot bypass a reserved waiter.** When a holder
releases with waiters, the [queue model](../formal/tla/impl/AtomicTaskQueue.tla)
reserves one of them immediately. A try that [races the waiter's enter callback](../formal/tla/impl/AtomicTaskQueueHandoffTry.cfg)
reports `busy_error`, even if the waiting list is now empty.
[`TrySnapshot` and `TryDecision` hold](../formal/tla/impl/AtomicTaskQueueMixed.cfg).

**Theorem — Handoff preserves callback order.** The previous holder's exit
callback can begin only after the selected enter callback returns, even
when the drain defers work. The queue and callback events together satisfy
`SerialGate.HistoryOf`. The [drain proof](#queue_drain-implementation)
supplies exit ordering and uniqueness. This assumes fresh operations, correct
callback sources and one-shot client and enter actions.
[Lean — `projection`, `obligations` and `history`](../formal/lean/Gates/TaskQueueHistory.lean).

**Model check — The observed callback order is consistent with the paper.**
The [history checker](../formal/tla/impl/SerialHistory.tla) finds a permitted
ordering of acquisitions, admissions and releases for every prefix with
[two ordinary calls](../formal/tla/impl/AtomicTaskQueueHistoryPair.cfg) or
[two ordinary calls and a try](../formal/tla/impl/AtomicTaskQueueHistoryMixed.cfg)
(`Explainable`). It checks callback order without prescribing a callback thread.

The callback model assumes sequential consistency and distinct, single-use nodes.
TLC checks [three ordinary calls](../formal/tla/impl/AtomicTaskQueue.cfg)
and variants with [one try](../formal/tla/impl/AtomicTaskQueueMixed.cfg)
or [two tries](../formal/tla/impl/AtomicTaskQueueTries.cfg).
`Conservation`, `Exclusive`, `UniqueAdmission`, `DirectAdmission`, `Handoff`
and `CallbackOrder` hold.

### Address reuse

**Theorem — Reusing an address preserves the waiting list.** A successful
push links to the current head even after ABA. Only the holder can pop, so
a matching release CAS still has the correct successor. The detached node
is absent from the remaining chain.
[Lean — `recycledPush`, `stablePop` and `detach`](../formal/lean/Gates/AtomicTaskQueue.lean).

**Model check — ABA does not corrupt the waiting list.** A producer can
observe the same head address twice, even though it now belongs to a different
waiter. TLC [reaches this ABA scenario](../formal/tla/impl/AtomicTaskQueueABA.cfg)
(`NoRecycledPush` fails). With four requests at three addresses, the waiting
list remains intact ([`Chain` and `StablePop` hold](../formal/tla/impl/AtomicTaskQueueReuse.cfg)).

Both Lean and the [TLA+ reuse model](../formal/tla/impl/AtomicTaskQueueReuse.tla)
assume distinct live waiter addresses and allow stale pointers to be copied
and compared by address. After reuse, a matching link must refer to the live
node. Neither model verifies C++ memory ordering or object lifetimes.

### Progress

**Theorem — The queue drains after successful arrivals stop.** A mismatched
comparison implies an intervening queue update. With finite interference and
fair, nonspurious retries, a pending operation commits. If each holder starts
exit and gets such retries, the queue eventually stays empty and the pointer
stays idle. Exit callbacks can still be pending.
[Lean — `interference`, `retryProgress`, `drains` and `eventuallyIdle`](../formal/lean/Gates/TaskQueueProgress.lean).

**Theorem — A scheduled enqueue reaches exit under fair service.** Once
successful arrivals stop, only finitely many releases can interfere with an
ordinary enqueue, even if it has yet to publish its node. This assumes scheduled
retries, atomic progress, enter callbacks that run and return, clients that
start exit and the dispatch guarantee below.
[Lean — `commits`](../formal/lean/Gates/TaskQueueRetry.lean),
[`finiteInterference`, `completes` and `enqueueCompletes`](../formal/lean/Gates/TaskQueueCompletion.lean).

**Theorem — Every pending exit runs.** Once the queue empties and all enter
callbacks return, the scheduler need only run some pending exit
whenever any remain. With finitely many one-shot callbacks, each successful
request gets exactly one exit callback. A failed try gets one error callback
under fair error dispatch.
[Lean — `delivery` and `terminal`](../formal/lean/Gates/TaskQueueCompletion.lean).

**Model check — All three calls finish under fair service.** `Complete` assumes
that atomic operations make progress, callbacks return and holders eventually
release. A [queued request can finish before its publisher returns](../formal/tla/impl/AtomicTaskQueuePaused.cfg)
(`NoEarlyDelivery` fails).

**Counterexample — Starvation (accepted).** With recurring arrivals, two writers can alternate
while an older waiter stays at the bottom of the stack. [`Served` fails](../formal/tla/impl/LifoStarvation.cfg)
even though [`Transfers` holds](../formal/tla/impl/LifoTransfers.cfg). [exec.gates.general] ¶10
requires eventual admission. The [selection model](../formal/tla/impl/QueueSelection.tla) starts
with one holder and one waiter and assumes fair releases and successful queue updates.

### Application correctness

**Theorem — The counter eventually reports two.** Both increments must
stay inside their reservations. The observer starts after both exits and
reads the synchronized result. Eventual output needs finite submissions,
scheduled retries, client exits and fair dispatch. The value of any
reported answer is independent of those progress assumptions.
[Lean — `safety`, `correctAnswer` and `eventuallyTwo`][gate-refinement].

**Model check — Two increments and a report give two.** With fair service,
[`Contained`, `DrainOrder`, `Correct` and `Reported` hold](../formal/tla/impl/AtomicTaskQueueCounter.cfg).
Releasing before writing breaks [`Contained`](../formal/tla/impl/AtomicTaskQueueCounterEarly.cfg)
and can [lose an increment](../formal/tla/impl/AtomicTaskQueueCounterLost.cfg) (`Correct`).
Dropping the final exit breaks [`Delivered`](../formal/tla/impl/AtomicTaskQueueCounterDrop.cfg)
and [`Reported`](../formal/tla/impl/AtomicTaskQueueCounterMissing.cfg) even with an empty gate.

### Other results

- [`service` and `output`](../formal/lean/Gates/TaskQueueCompletion.lean) transfer the
  progress guarantee to a client that produces an answer after exit.
- [`refreshed`](../formal/lean/Gates/TaskQueueRetry.lean) shows that a scheduled
  retry loop cannot keep using an observation from before a fixed cutoff.
- `Explainable` also holds for [one ordinary call](../formal/tla/impl/AtomicTaskQueueHistorySingle.cfg)
  and [one racing a try](../formal/tla/impl/AtomicTaskQueueHistoryTry.cfg).
- Even one producer can [retry forever](../formal/tla/impl/QueueRetry.cfg) if every
  weak compare-exchange fails spuriously. [`Complete` holds](../formal/tla/impl/QueueRetryProgress.cfg)
  when enabled non-retry steps get fair service.
- The [C++ tests](../tests/beman/gates/task_queue.test.cpp) exercise concurrent
  acquisition of an idle gate and reuse of waiter storage under contention.

## `shared_serial_gate` implementation

### Reader batches and writer preference

**Theorem — Writer preference satisfies the inferred shared gate rules.**
A waiting writer closes admission to new readers, including tries. The last
holder reserves one writer or, if none waits, all waiting readers. The entire
batch counts as active before the first callback. The proof assumes atomic
queue updates, fresh requests and the scope and drain contracts.
[Lean — `refines`, `counted`, `projection` and `history`][rw-queue].

**Theorem — Every successful request in a finite workload completes.**
Each started exit must get a finite period of lock contention with fair
service. Clients must start exit, and published callbacks must run and
return. No fairness between readers and writers is needed.
[Lean — `grant`][rw-queue], [`service`, `completes` and `exactlyOnce`][gate-refinement].

**Model check — The shared queue model excludes writers for the entire reader batch.**
The last holder reserves one waiting writer or, if none waits, all waiting readers.
Even if one reader [finishes before the next starts](../formal/tla/impl/RwTaskQueueSplit.cfg)
(`NoSplit` fails), the remaining readers keep their reservations. Counting only
the first reader [breaks `Compatible`](../formal/tla/impl/RwTaskQueueShort.cfg).

The [queue model](../formal/tla/impl/RwTaskQueue.tla) treats each locked update as atomic.
Registration records acquisition, reservation records admission, and release can
reserve successors in the same step. Enter callbacks start asynchronous work and
return in one step. TLC checks [five calls including a speculative reader](../formal/tla/impl/RwTaskQueue.cfg)
and [four including a speculative writer](../formal/tla/impl/RwTaskQueueTryWriter.cfg).
`Reservations`, `Compatible`, `Policy` and `TryDecision` hold. With fair service
of this finite workload, `Complete` holds. This checks selected paper obligations,
without establishing full history refinement or C++ memory ordering.

**Counterexample — Reader starvation (accepted).** Two writers can alternate forever while
a queued reader waits. The [selection model](../formal/tla/impl/QueueSelection.tla) gives
releases fair service. [`Transfers` holds](../formal/tla/impl/WriterPreferenceTransfers.cfg)
but [`Served` fails](../formal/tla/impl/WriterPreferenceStarvation.cfg). This execution
is ruled out by [exec.gates.general] ¶10.

### Queue lock and deadlock

**Theorem — Internal flag waits cannot deadlock the queue.** If a thread
sleeps, an owner, notifier or contender can advance. The owner can clear
the flag without invoking user code. The result extends to a deadlock-free
client when the threads needed for wakeup do not block on receivers or
schedulers. Their actual dependencies must be included in the client model.
[Lean — `ownerCanRelease`, `outside`, `deadlockFree` and `combined`][lock].

**Model check — The queue lock model stays deadlock-free with three callers.**
A caller can [sleep on the internal flag](../formal/tla/impl/SynchronizedValueWait.cfg)
(`NoContention` fails). The owner can always clear the flag before invoking
callbacks, without waiting for a gate holder to finish its work.
[`OwnerCanRelease`, `Outside` and `ThreadSafety` hold](../formal/tla/impl/SynchronizedValue.cfg).

The [lock model](../formal/tla/impl/SynchronizedValue.tla) separates clear from notification.
An awakened caller can acquire the flag and eventually wake another sleeper.
`Complete` assumes one bounded update per caller, fair service and returning callbacks.

### Application correctness

**Theorem — A shared observer eventually reports two.** The increments
are exclusive. The observer must see both writes and be submitted after
both exits. The same finite service assumptions apply.
[Lean — `prefixPath`, `correctAnswer` and `eventuallyTwo`][gate-refinement].

### Other results

- [`fieldDecision`, `acquireCounts`, `admitCounts` and `releaseCounts`][rw-queue]
  relate the count and flag tests to the queue. Counts must not overflow.
- [`fieldDestruction`][rw-queue] shows the destructor detects every outstanding
  reservation or waiter.
- [`decreases`, `finishes` and `released`][lock] cover a finite set of lock
  operations. Unbounded arrivals can still starve a caller.
- Selecting [waiting readers first](../formal/tla/impl/RwTaskQueueReadersFirst.cfg) also passes
  `Reservations`, `Compatible`, `Policy` and `Complete` for four calls. This is an alternative policy.
- The [counter](../formal/tla/impl/RwTaskQueueCounter.tla) uses two exclusive increments and a
  shared report. [`Correct`, `Reported` and `DrainOrder` hold](../formal/tla/impl/RwTaskQueueCounter.cfg).
  Early release breaks [`Contained`](../formal/tla/impl/RwTaskQueueCounterEarly.cfg) and can lose
  an update ([`Correct`](../formal/tla/impl/RwTaskQueueCounterLost.cfg)). Dropping the report's
  exit breaks [`Delivered`](../formal/tla/impl/RwTaskQueueCounterDrop.cfg) and [`Reported`](../formal/tla/impl/RwTaskQueueCounterMissing.cfg).

## `queue_drain` implementation

**Theorem — Deferral preserves callback ownership and order.** Enter callbacks
return before their corresponding exit. Deferred exits run in reverse order.
Fresh nodes belong to one dispatching thread and are unlinked before invocation.
After the last installation, fair traversal with returning callbacks delivers
every remaining node.
[Lean — `order`, `unique`, `dispatch`, `retained` and `completion`][drain].

**Theorem — Synchronous handoffs can reuse one drain frame.** Deferral to
the same queue with no pending sibling adds no frame. An inline exit masks
that drain during reentry. This bounds drain depth for eligible chains only.
[Lean — `routed`, `inlineReentry`, `reuse` and `depth`][drain].

**Counterexample — A callback can deadlock its own thread (accepted).** A callback releases
the gate, defers its successor to the current drain, then calls `sync_wait` on
work that needs that successor. The same thread must return from the callback
to dispatch it. [`ThreadSafety` fails](../formal/tla/impl/QueueDrainWait.cfg).

P4366 assumes that each work item eventually completes once it starts.
[exec.gates.general] permits deferred delivery, so the callback cannot
rely on its successor running before it returns. That dependency puts this
client outside the paper's progress guarantee.

[Suspending and returning control](../formal/tla/impl/QueueDrain.cfg) lets the drain continue.
[Disabling dispatch](../formal/tla/impl/QueueDrainStall.cfg) breaks `Delivered` without a
blocked thread (`ThreadSafety` holds).

**Model check — The drain model delivers each callback once in the required order under fair service.**
Enter callbacks run in list order before the corresponding exit. Deferred exits run in reverse order.
Each callback can destroy its own node.
TLC checks `Order`, `Unique`, `Lifetime` and, with fair service, `Delivered` for
[two independent chains](../formal/tla/impl/QueueDrain.cfg), [nested gates](../formal/tla/impl/QueueDrainNested.cfg),
[a pending sibling](../formal/tla/impl/QueueDrainBatch.cfg) and [an inline exit that reenters](../formal/tla/impl/QueueDrainInline.cfg).
[Reading after destruction](../formal/tla/impl/QueueDrainLateRead.cfg) breaks `Lifetime`.
[Exiting early](../formal/tla/impl/QueueDrainPremature.cfg) breaks `Order`.

The [drain model](../formal/tla/impl/QueueDrain.tla) uses scripted releases with up to six nodes
per thread. Both [counter clients](../formal/tla/impl/CounterClient.tla) track the same
[drain frames](../formal/tla/impl/DrainFrames.tla) with at most one successor per release.
Arbitrary recursion, pointer reuse and C++ object lifetimes remain outside these checks.

## `serialized_access` implementation

**Theorem — Protection lasts until the inner sender completes.** A failed
try skips the function. Returning an inner sender keeps the reservation
through its value, error or stopped completion. This uses the contracts
of `within`, `then` and `let_value`.
[Lean — `busySkips`, `exitAfterCompletion` and `covered`][access],
[`access`][gate-refinement].

**Theorem — Completed operations preserve the client's invariant.** All
access must stay inside the protected interval. Readers only observe,
and exclusive updates must restore the invariant on every completion path.
[Lean — `noOverlap` and `invariant`][access].

**Model check — The adaptor model prevents conflicting calls from overlapping
on both gate types.** A failed try skips the function. Access lasts through
the synchronous call or until the inner sender completes.
[Releasing at launch](../formal/tla/impl/SerializedAccessEarly.cfg)
lets a speculative reader overlap an unfinished writer (`NoOverlap` fails).

The [adaptor model](../formal/tla/impl/SerializedAccess.tla) checks [two](../formal/tla/impl/SerializedAccessSerial.cfg) or
[three calls](../formal/tla/impl/SerializedAccessSerialMixed.cfg) on the default serial gate,
and three on the shared gate with
[mixed access](../formal/tla/impl/SerializedAccess.cfg) or [exclusive access only](../formal/tla/impl/SerializedAccessExclusive.cfg).
`BusySkips`, `Covered`, `NoOverlap` and `Order` hold across value, error, stopped
and busy paths. `Done` assumes fair service and eventual inner completion.
The model assumes the scope and sender contracts and excludes escaping references.

[gate-refinement]: ../formal/lean/Gates/GateRefinement.lean
[rw-queue]: ../formal/lean/Gates/RwTaskQueue.lean
[lock]: ../formal/lean/Gates/SynchronizedValue.lean
[drain]: ../formal/lean/Gates/QueueDrain.lean
[access]: ../formal/lean/Gates/SerializedAccess.lean
[serial-proof]: ../formal/lean/Gates/SerialGate.lean
[shared-proof]: ../formal/lean/Gates/SharedSerialGate.lean
[transition-proof]: ../formal/lean/Gates/GateTransitions.lean
[gate-client]: ../formal/lean/Gates/GateClient.lean
[order-model]: ../formal/tla/GateOrder.tla
[composition]: ../formal/lean/Gates/Composition.lean
[correctness]: ../formal/lean/Gates/Correctness.lean
[deadlock-proofs]: ../formal/lean/Gates/Deadlock.lean
[handoff]: ../formal/tla/Handoff.tla
[fifo]: ../formal/tla/Fifo.tla
[exec.async.ops]: https://eel.is/c++draft/exec.async.ops#8
[dependencies]: ../formal/lean/Gates/Dependencies.lean
[progress]: ../formal/lean/Gates/Progress.lean
[protocol]: ../formal/lean/Gates/GateProtocol.lean
[gate-protocol]: ../formal/tla/GateProtocol.tla
[application]: ../formal/tla/Application.tla
[tla-dependencies]: ../formal/tla/Dependencies.tla
[deadlock]: https://eel.is/c++draft/defns.deadlock
