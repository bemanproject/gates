-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import Gates.Dependencies
import Gates.Progress

/-!
# Deadlock freedom under composition with a gate

A gate history orders events but does not say which threads block. Observe
the thread waits at each prefix as well. Split a call into separate gate
and client steps when it invokes a receiver inline. No progress assumption
is needed for the thread results.
-/

namespace Gates.Deadlock

open Dependencies GateProtocol

variable {Id Thread Condition : Type}

/-- An execution of one gate and its environment, including receiver code.

At prefix `n`, the next step records `history n` and changes the waits from
`waits n` to `waits (n+1)`. Internal steps can record `Event.idle`. -/
structure Execution (Id Thread Condition : Type) where
  /-- Gate events observed in this execution. -/
  history : History Id
  /-- The thread waits and all ways to satisfy each wait at a prefix. -/
  waits : Nat → Waits Thread Condition
  /-- Identifies internal gate work when no protocol event occurs. -/
  internal : Nat → Prop

variable (run : Execution Id Thread Condition)

/-- Gate operations and internal gate work. Receiver code counts as client work even when inline. -/
def Execution.gateStep (n : Nat) : Prop :=
  match run.history n with
  | .acquire .. | .admit .. | .release .. => True
  | .idle => run.internal n
  | _ => False

/-- No thread is blocked at this snapshot. -/
def NonBlocking (w : Waits Thread Condition) := ∀ t c, ¬ w.blockedOn t c

/-- Steps selected by `part` introduce no new thread waits. They may change how a wait can end. -/
def NeverBlocks (part : Nat → Prop) :=
  ∀ n, part n → ∀ t c, (run.waits (n+1)).blockedOn t c → (run.waits n).blockedOn t c

/-- D1. A nonblocking gate and nonblocking client preserve the absence of thread waits at every prefix. -/
theorem preservesNonBlocking (initial : NonBlocking (run.waits 0))
    (gate : NeverBlocks run run.gateStep)
    (client : NeverBlocks run (fun n => ¬ run.gateStep n)) :
    ∀ n, NonBlocking (run.waits n) := by
  intro n
  induction n with
  | zero => exact initial
  | succ n ih =>
    intro t c blocked
    by_cases own : run.gateStep n
    · exact ih t c (gate n own t c blocked)
    · exact ih t c (client n own t c blocked)

/-- D1. Composing nonblocking components from an unblocked state precludes C++ deadlock. -/
theorem nonBlockingDeadlockFree (initial : NonBlocking (run.waits 0))
    (gate : NeverBlocks run run.gateStep)
    (client : NeverBlocks run (fun n => ¬ run.gateStep n)) :
    ∀ n, ¬ CppDeadlock (run.waits n) :=
  fun n => noBlocking _ (preservesNonBlocking run initial gate client n)

/-- Every wait in `actual` also occurs in the reference snapshot. -/
def WaitsIncluded (actual reference : Waits Thread Condition) :=
  ∀ t c, actual.blockedOn t c → reference.blockedOn t c

/-- Each reference way to end a wait remains possible with at most the same thread dependencies.

The reference must describe at least one route for each blocked condition.
The composed system may offer additional alternatives. -/
def PreservesRoutes (actual reference : Waits Thread Condition) :=
  ∀ t c, actual.blockedOn t c →
    (∃ r, reference.route c r) ∧
    ∀ r, reference.route c r → ∃ q, actual.route c q ∧ ∀ u, q u → r u

/-- A deadlocked group remains deadlocked in the reference if waits and escape routes are preserved. -/
theorem reflectDeadlock {actual reference : Waits Thread Condition}
    (included : WaitsIncluded actual reference) (routes : PreservesRoutes actual reference)
    (dead : CppDeadlock actual) : CppDeadlock reference := by
  obtain ⟨group, member, closed⟩ := dead
  refine ⟨group, member, ?_⟩
  intro t ht
  obtain ⟨c, blocked, _, trapped⟩ := closed t ht
  obtain ⟨existsRoute, preserve⟩ := routes t c blocked
  refine ⟨c, included t c blocked, existsRoute, ?_⟩
  intro r hr
  obtain ⟨q, hq, subset⟩ := preserve r hr
  obtain ⟨u, needed, inside⟩ := trapped q hq
  exact ⟨u, subset u needed, inside⟩

/-- A reference execution aligned with the gated one. A gate step leaves the reference unchanged.

Client steps must preserve inclusion of blocked waits. Routes are checked
at every prefix because even a step that blocks nobody can change them. -/
structure Compatible (reference : Nat → Waits Thread Condition) : Prop where
  -- Initial waits already exist in the reference.
  initial : WaitsIncluded (run.waits 0) (reference 0)
  -- A gate step has no corresponding client step.
  internal : ∀ n, run.gateStep n → reference (n+1) = reference n
  -- A matching client step preserves the correspondence of blocked threads.
  client : ∀ n, ¬ run.gateStep n → WaitsIncluded (run.waits n) (reference n) →
    WaitsIncluded (run.waits (n+1)) (reference (n+1))
  -- Every reference alternative still has a route without additional required threads.
  routes : ∀ n, PreservesRoutes (run.waits n) (reference n)

/-- D2. A nonblocking gate preserves deadlock freedom when it preserves client waits and escape routes. -/
theorem preservesDeadlockFreedom (reference : Nat → Waits Thread Condition)
    (free : ∀ n, ¬ CppDeadlock (reference n))
    (gate : NeverBlocks run run.gateStep) (matchRun : Compatible run reference) :
    ∀ n, ¬ CppDeadlock (run.waits n) := by
  have included (n : Nat) : WaitsIncluded (run.waits n) (reference n) := by
    induction n with
    | zero => exact matchRun.initial
    | succ n ih =>
      by_cases own : run.gateStep n
      · rw [matchRun.internal n own]
        exact fun t c b => ih t c (gate n own t c b)
      · exact matchRun.client n own ih
  exact fun n dead => free n (reflectDeadlock (included n) (matchRun.routes n) dead)

variable {h : History Id}

/-- The eventual-release part of [exec.gates.general] paragraph 10, even under continuous arrivals. -/
def EventualRelease (h : History Id) :=
  ∀ i n, Success h i n → ∃ m ≥ n, Released h i m

/-- A nonempty group of outstanding requests whose releases each require an earlier release
by a member of the same group. This captures the temporal consequence of a cycle.
A permanent stall also satisfies it, so it cannot diagnose the cause of a stall. -/
def ReservationCycle (h : History Id) (n : Nat) :=
  ∃ group : Id → Prop, (∃ i, group i) ∧
    (∀ i, group i → Outstanding h i n) ∧
    ∀ i, group i → ∀ m ≥ n, ∀ batch, h m = .release i batch →
      ∃ j, group j ∧ Released h j m

/-- D3. Eventual release excludes a closed cycle of outstanding reservation dependencies,
even with further arrivals. Pending callbacks can still deadlock after release. -/
theorem noReservationCycle (eventual : EventualRelease h) (n : Nat) :
    ¬ ReservationCycle h n := by
  rintro ⟨group, ⟨i, member⟩, pending, requiresEarlier⟩
  have none (m : Nat) : ∀ j, group j → ¬ Released h j m := by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      rintro j inside ⟨batch, k, lt, release⟩
      by_cases early : k < n
      · exact (pending j inside).2 ⟨batch, k, early, release⟩
      obtain ⟨u, hu, prior⟩ := requiresEarlier j inside k (by omega) batch release
      exact ih k lt u hu prior
  obtain ⟨m, _, released⟩ := eventual i n (pending i member).1
  exact none m i member released

/-- For a finite workload, service suffices to exclude a reservation cycle without assuming
individual eventual release, fair selection or delivery of exit completions. -/
theorem noReservationCycleOfFiniteService {ids : List Id} {cut : Nat}
    (law : Legal h) (service : Progress.Service h) (closed : Progress.Closed h ids cut)
    (n : Nat) : ¬ ReservationCycle h n := by
  obtain ⟨k, _, empty⟩ := Progress.drains law service closed
  apply noReservationCycle
  intro i m acquired
  refine ⟨max k m, Nat.le_max_right k m, ?_⟩
  apply Classical.byContradiction
  intro pending
  exact empty _ (Nat.le_max_left k m) i ⟨seenMono acquired (Nat.le_max_right k m), pending⟩

/-- Service for one handoff. Exit delivery is required only once all selected callbacks return.
The receiver assumptions apply only to this batch and the releasing request. -/
structure HandoffService (h : History Id) (i : Id) (batch : Id → Prop) : Prop where
  -- Selected requests are eventually admitted and receive their enter callbacks.
  enter : ∀ n, Seen h (.release i batch) n → ∀ j, batch j → ∃ m ≥ n, Seen h (.enter j) m
  -- The selected enter callbacks eventually return.
  returned : ∀ j, batch j → ∀ n, Seen h (.enter j) n → ∃ m ≥ n, Seen h (.returned j) m
  -- Once the batch has returned, the releasing operation receives its exit completion.
  deliver : ∀ n, Seen h (.release i batch) n → (∀ j, batch j → Seen h (.returned j) n) →
    ∃ m ≥ n, Seen h (.exit i) m
  -- The releasing operation's exit callback eventually returns.
  finish : ∀ n, Seen h (.exit i) n → ∃ m ≥ n, Seen h (.exitReturned i) m

/-- A finite batch whose members individually return has a common prefix after all returns. -/
theorem batchReturns {batch : Id → Prop} (n : Nat) (ids : List Id)
    (finite : ∀ j, batch j → j ∈ ids)
    (returns : ∀ j, batch j → ∃ m, Seen h (.returned j) m) :
    ∃ k ≥ n, ∀ j, batch j → Seen h (.returned j) k := by
  have bound (xs : List Id) : ∃ k ≥ n, ∀ j ∈ xs, batch j → Seen h (.returned j) k := by
    induction xs with
    | nil => exact ⟨n, Nat.le_refl n, by simp⟩
    | cons j xs ih =>
      obtain ⟨k, nk, tail⟩ := ih
      by_cases selected : batch j
      · obtain ⟨b, ret⟩ := returns j selected
        refine ⟨max k b, by omega, ?_⟩
        intro u mem hu
        rcases List.mem_cons.mp mem with rfl | rest
        · exact seenMono ret (Nat.le_max_right _ _)
        · exact seenMono (tail u rest hu) (by omega)
      · refine ⟨k, nk, ?_⟩
        intro u mem hu
        rcases List.mem_cons.mp mem with rfl | rest
        · contradiction
        · exact tail u rest hu
  obtain ⟨k, nk, ready⟩ := bound ids
  exact ⟨k, nk, fun j hj => ready j (finite j hj) hj⟩

/-- D4. For a finite batch, individual callback progress gives one prefix by which the entire
handoff has returned, including the releasing operation's exit receiver. -/
theorem handoffCompletes {i : Id} {batch : Id → Prop} {n : Nat}
    (release : Seen h (.release i batch) n) (service : HandoffService h i batch)
    (ids : List Id) (finite : ∀ j, batch j → j ∈ ids) :
    ∃ m ≥ n, (∀ j, batch j → Seen h (.returned j) m) ∧
      Seen h (.exit i) m ∧ Seen h (.exitReturned i) m := by
  have returns : ∀ j, batch j → ∃ m, Seen h (.returned j) m := by
    intro j selected
    obtain ⟨a, _, enter⟩ := service.enter n release j selected
    obtain ⟨b, _, ret⟩ := service.returned j selected a enter
    exact ⟨b, ret⟩
  obtain ⟨k, nk, allDone⟩ := batchReturns n ids finite returns
  obtain ⟨a, ka, exit⟩ := service.deliver k (seenMono release nk) allDone
  obtain ⟨b, ab, ret⟩ := service.finish a exit
  exact ⟨b, by omega, fun j hj => seenMono (allDone j hj) (by omega), seenMono exit ab, ret⟩

/-- A thread has a way past each wait whose dependencies themselves have independent ways out.
Each dependency chain ends at runnable threads or routes requiring no thread. Include indirect
dependencies such as a queued action that cannot run until a receiver returns. -/
inductive Independent (w : Waits Thread Condition) : Thread → Prop
  /-- One route per wait suffices. Other routes may depend on the receiver itself. -/
  | via (t : Thread) (route : Condition → Thread → Prop)
      (valid : ∀ c, w.blockedOn t c → w.route c (route c))
      (next : ∀ c, w.blockedOn t c → ∀ u, route c u → Independent w u) : Independent w t

/-- An independent thread cannot belong to any closed group of blocked threads. -/
theorem outsideClosedGroup {w : Waits Thread Condition} {t : Thread}
    (safe : Independent w t) {group : Thread → Prop}
    (closed : ∀ u, group u → ∃ c, w.blockedOn u c ∧
      ∀ r, w.route c r → ∃ v, r v ∧ group v) : ¬ group t := by
  induction safe with
  | via t route valid _ ih =>
    intro member
    obtain ⟨c, blocked, trapped⟩ := closed t member
    obtain ⟨v, needed, inside⟩ := trapped (route c) (valid c blocked)
    exact ih c blocked v needed inside

/-- D5. Handoff receivers with independent escape routes cannot participate in a deadlock.
For the remaining threads one route per wait must descend in rank or reach a receiver.
No receiver is assumed to return eventually. -/
theorem receiverIndependence (w : Waits Thread Condition) (receiver : Thread → Prop)
    (safe : ∀ t, receiver t → Independent w t) (rank : Thread → Nat)
    (rest : ∀ t, ¬ receiver t → ∀ c, w.blockedOn t c →
      ∃ r, w.route c r ∧ ∀ u, r u → receiver u ∨ rank u < rank t) : ¬ CppDeadlock w := by
  rintro ⟨group, ⟨t, member⟩, closed⟩
  have outside : ∀ u, group u → ¬ receiver u := by
    intro u inside active
    refine outsideClosedGroup (safe u active) (group := group) ?_ inside
    intro v hv
    obtain ⟨c, b, _, trapped⟩ := closed v hv
    exact ⟨c, b, trapped⟩
  induction t using (measure rank).wf.induction with
  | h t ih =>
    obtain ⟨c, b, _, trapped⟩ := closed t member
    obtain ⟨r, route, lower⟩ := rest t (outside t member) c b
    obtain ⟨u, needed, inside⟩ := trapped r route
    exact ih u ((lower u needed).resolve_left (outside u inside)) inside

/-- A member of the group can satisfy its chosen wait without any member advancing past a wait. -/
def Escape (w : Waits Thread Condition) (group : Thread → Prop)
    (wait : ∀ t, group t → Condition) :=
  ∃ t, ∃ ht : group t, ∃ r, w.route (wait t ht) r ∧ ∀ u, r u → ¬ group u

/-- Preserve one way out per blocked group. The escaping thread and route may both change.
The reference must account for each observed wait and list at least one route for it. -/
structure PreservesEscapes (actual reference : Waits Thread Condition) : Prop where
  -- No new blocked wait appears in the projected execution.
  included : WaitsIncluded actual reference
  -- An omitted reference condition cannot serve as evidence of independence.
  covered : ∀ t c, actual.blockedOn t c → ∃ r, reference.route c r
  -- A group that had an independent way out still has one.
  escape : ∀ group (wait : ∀ t, group t → Condition),
    (∀ t (ht : group t), actual.blockedOn t (wait t ht)) →
    Escape reference group wait → Escape actual group wait

/-- Preserving all routes as in D2 suffices to preserve a group's escape. -/
theorem routesPreserveEscapes {actual reference : Waits Thread Condition}
    (included : WaitsIncluded actual reference) (routes : PreservesRoutes actual reference) :
    PreservesEscapes actual reference := by
  refine ⟨included, fun t c b => (routes t c b).1, ?_⟩
  rintro group wait blocked ⟨t, ht, r, hr, outside⟩
  obtain ⟨q, hq, subset⟩ := (routes t _ (blocked t ht)).2 r hr
  exact ⟨t, ht, q, hq, fun u hu => outside u (subset u hu)⟩

/-- D6. Restricting executions preserves thread deadlock freedom when the projection
accounts for blocked waits and retains at least one escape per group. -/
theorem restrictionDeadlockFree {C A : Type} {step : C → C → Prop} {ref : A → A → Prop}
    {initial : C} {start : A} {project : C → A}
    (sim : Composition.Simulation step ref initial start project)
    (actual : C → Waits Thread Condition) (reference : A → Waits Thread Condition)
    (free : ∀ a, Composition.Path ref start a → ¬ CppDeadlock (reference a))
    (preserve : ∀ x, sim.invariant x → PreservesEscapes (actual x) (reference (project x)))
    {x} (path : Composition.Path step initial x) : ¬ CppDeadlock (actual x) := by
  classical
  obtain ⟨inv, projected⟩ := Composition.projectPath sim path
  have keep := preserve x inv
  rintro ⟨group, member, closed⟩
  let wait := fun t ht => Classical.choose (closed t ht)
  have spec := fun t ht => Classical.choose_spec (closed t ht)
  have blocked : ∀ t (ht : group t), (actual x).blockedOn t (wait t ht) :=
    fun t ht => (spec t ht).1
  have escape : Escape (reference (project x)) group wait := by
    apply Classical.byContradiction
    intro none
    apply free _ projected
    refine ⟨group, member, ?_⟩
    intro t ht
    exact ⟨wait t ht, keep.included t _ (blocked t ht), keep.covered t _ (blocked t ht),
      fun r hr => Classical.byContradiction fun stuck =>
        none ⟨t, ht, r, hr, fun u hu inside => stuck ⟨u, hu, inside⟩⟩⟩
  obtain ⟨t, ht, r, route, outside⟩ := keep.escape group wait blocked escape
  obtain ⟨u, hu, inside⟩ := (spec t ht).2.2 r route
  exact outside u hu inside

end Gates.Deadlock
