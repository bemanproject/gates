-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import Gates.TaskQueueHistory
import Gates.TaskQueueRetry

/-!
# Completion of serial queue requests

A finite set of successful acquisitions bounds interference even if clients
have yet to start exit. Use this fact before invoking the retry theorem,
so eventual release is a consequence of service rather than a premise.
-/

namespace Gates.TaskQueueCompletion

open GateProtocol GateTransitions TaskQueueProgress TaskQueueHistory

variable {Id Addr : Type} [DecidableEq Addr] {addr : Id → Addr} {spec : Id → Prop}
    {run : Schedule addr spec} {h : History Id} {ids : List Id} {cut : Nat}

private theorem visible (a : Aligned run h) {n : Nat} (update : Update run n) :
    (∃ i, h n = .acquire i true) ∨ ∃ i p, h n = .release i p := by
  cases a.tick n with
  | localStep _ silent => simp [Update, silent] at update
  | single _ events => simpa [Update, events, eq_comm] using update
  | pair n k tick events silent _ =>
    rcases tick with rfl | rfl
    · have c := commit a n (by simp [events])
      rw [events] at c
      generalize h n = e at c ⊢
      generalize h (n+1) = f at c
      generalize run.queue n = q at c
      generalize run.queue (n+1) = r at c
      cases c <;> simp
    · simp [Update, silent] at update

private theorem lastOccurrence (event : Id → Nat → Prop)
    (once : ∀ i k n, k < n → event i k → ¬ event i n) (xs : List Id) :
    ∃ bound, ∀ n ≥ bound, ∀ i ∈ xs, ¬ event i n := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons i xs ih =>
    obtain ⟨b, prev⟩ := ih
    by_cases ever : ∃ k, event i k
    · obtain ⟨k, e⟩ := ever
      refine ⟨max b (k+1), ?_⟩
      intro n le j mem
      rcases List.mem_cons.mp mem with rfl | old
      · exact once _ k n (by omega) e
      · exact prev n (by omega) j old
    · refine ⟨b, ?_⟩
      intro n le j mem
      rcases List.mem_cons.mp mem with rfl | old
      · exact fun e => ever ⟨n, e⟩
      · exact prev n le j old

/-- After a finite workload settles, only finitely many updates remain.
This uses at most one release per request, without assuming any release occurs. -/
theorem finiteInterference (a : Aligned run h) (d : Dispatch h)
    (closed : Progress.Closed h ids cut) : ∃ bound, ∀ n ≥ bound, ¬ Update run n := by
  have law := (history a d).toLegal
  obtain ⟨b, last⟩ := lastOccurrence (fun i n => ∃ p, h n = .release i p) (by
    rintro i k n lt ⟨p, rel⟩ ⟨_, later⟩
    exact (law.release later).1.2 ⟨p, k, lt, rel⟩) ids
  refine ⟨max b cut, ?_⟩
  intro n le update
  rcases visible a update with ⟨i, acq⟩ | ⟨i, p, rel⟩
  · have mem := (closed.fixed (n+1) (by omega) i).mp ⟨n, by omega, acq⟩
    exact law.fresh acq true ((closed.fixed n (by omega) i).mpr mem)
  · have acquired := admittedSuccess law (law.release rel).1.1
    exact last n (by omega) i ((closed.fixed n (by omega) i).mp acquired) ⟨p, rel⟩

/-- Receiver scheduling and client obligations. Each started exit runs a
weak CAS loop. After all enters return and the queue empties, a nonempty
collection of pending exits must make progress in some drain. -/
structure Service (run : Schedule addr spec) (h : History Id) : Prop where
  enter : ∀ i n, Admitted h i n → ∃ m ≥ n, Seen h (.enter i) m
  client : ∀ i n, Seen h (.enter i) n → ∃ m ≥ n, Seen h (.startExit i) m
  retry : ∀ i n, h n = .startExit i →
    Nonempty (TaskQueueRetry.Loop run (n+1) (fun k => ∃ p, h k = .release i p))
  returns : ∀ i n, Seen h (.enter i) n → ∃ m ≥ n, Seen h (.returned i) m
  dispatch : ∀ n, Empty h n → (∀ j, Admitted h j n → Seen h (.returned j) n) →
    (∃ i, Released h i n ∧ ¬ Seen h (.exit i) n) → ∃ m ≥ n, ∃ j, h m = .exit j

/-- Each started exit releases under retry scheduling and atomic progress.
Immediate admission in a decision supplies the paper's promise obligation. -/
theorem service (a : Aligned run h) (d : Dispatch h) (fair : Service run h)
    (closed : Progress.Closed h ids cut) : GateTransitions.Service h (promise h) where
  grant := fun _ n owed => ⟨n, Nat.le_refl _, owed⟩
  enter := fair.enter
  client := fair.client
  release := by
    rintro i n ⟨k, _, start⟩
    obtain ⟨loop⟩ := fair.retry i k start
    obtain ⟨b, quiet⟩ := finiteInterference a d closed
    obtain ⟨m, _, p, rel⟩ := TaskQueueRetry.commits loop (cut := b)
      (fun j le _ update => (quiet j le update).elim)
    exact ⟨max n (m+1), by omega, p, m, by omega, rel⟩

/-- System-wide dispatch progress suffices for individual exit delivery.
After all holders release and enter callbacks return, a pending exit would
force a new exit invocation. Only finitely many one-shot invocations exist. -/
theorem delivery (a : Aligned run h) (d : Dispatch h) (fair : Service run h)
    (closed : Progress.Closed h ids cut) : Progress.ExitDelivery h := by
  have paper := history a d
  have law := paper.toLegal
  obtain ⟨b, cutLe, empty⟩ := Progress.drains law
    (GateTransitions.service paper (service a d fair closed)) closed
  obtain ⟨last, none⟩ := lastOccurrence (fun i n => h n = .exit i) (by
    intro i k n lt prior later
    exact (law.exit later).1 ⟨k, lt, prior⟩) ids
  have returns : ∀ i ∈ ids, ∃ m, Seen h (.returned i) m := by
    intro i mem
    have success := (closed.fixed b cutLe i).mpr mem
    have released : Released h i b := by
      apply Classical.byContradiction
      exact fun pending => empty b (Nat.le_refl _) i ⟨success, pending⟩
    obtain ⟨k, _, enter⟩ := fair.enter i b (releasedAdmitted law released)
    obtain ⟨m, _, ret⟩ := fair.returns i k enter
    exact ⟨m, ret⟩
  intro i n rel
  obtain ⟨k, le, all⟩ := Deadlock.batchReturns (max n (max b last)) ids
    (batch := fun j => j ∈ ids) (fun _ mem => mem) returns
  refine ⟨k, by omega, ?_⟩
  apply Classical.byContradiction
  intro pending
  have returned : ∀ j, Admitted h j k → Seen h (.returned j) k :=
    fun j adm => all j ((closed.fixed k (by omega) j).mp (admittedSuccess law adm))
  obtain ⟨m, later, j, exit⟩ := fair.dispatch k (empty k (by omega)) returned
    ⟨i, releasedMono rel (by omega), pending⟩
  obtain ⟨p, prior, _⟩ := (law.exit exit).2
  have success := admittedSuccess law (releasedAdmitted law ⟨p, prior⟩)
  exact none m (by omega) j ((closed.fixed m (by omega) j).mp success) exit

/-- Every successful request in a finite workload reaches admission,
release and exit delivery, even with LIFO selection. -/
theorem completes (a : Aligned run h) (d : Dispatch h) (fair : Service run h)
    (closed : Progress.Closed h ids cut) {i n} (success : Success h i n) :
    ∃ m ≥ n, Admitted h i m ∧ Released h i m ∧ Seen h (.exit i) m := by
  have paper := history a d
  have served := service a d fair closed
  exact GateTransitions.completes paper served
    (delivery a d fair closed) closed success

/-- Start before publication. A scheduled ordinary enqueue reaches a
successful CAS and ultimately receives its exit completion. The finite
workload condition does not require this caller to have acquired yet. -/
theorem enqueueCompletes (a : Aligned run h) (d : Dispatch h) (fair : Service run h)
    (closed : Progress.Closed h ids cut) {i : Id} {start : Nat}
    (loop : TaskQueueRetry.Loop run start (fun k => h k = .acquire i true)) :
    ∃ k ≥ start, h k = .acquire i true ∧ ∃ m > k, h m = .exit i := by
  obtain ⟨b, quiet⟩ := finiteInterference a d closed
  obtain ⟨k, le, acq⟩ := TaskQueueRetry.commits loop (cut := b)
    (fun j later _ update => (quiet j later update).elim)
  obtain ⟨_, _, _, _, m, _, exit⟩ := completes a d fair closed
    (i := i) (n := k+1) ⟨k, by omega, acq⟩
  have law := (history a d).toLegal
  obtain ⟨p, rel, _⟩ := (law.exit exit).2
  obtain ⟨j, lt, prev⟩ := admittedSuccess law (releasedAdmitted law ⟨p, rel⟩)
  have same : k = j := by
    rcases Nat.lt_trichotomy k j with early | eq | late
    · exact (law.fresh prev true ⟨k, early, acq⟩).elim
    · exact eq
    · exact (law.fresh acq true ⟨j, late, prev⟩).elim
  exact ⟨k, le, acq, m, by omega, exit⟩

/-- Each acquisition has a unique terminal callback invocation. For a busy
try this is the error callback, which needs its own dispatch assumption. -/
theorem terminal (a : Aligned run h) (d : Dispatch h) (fair : Service run h)
    (closed : Progress.Closed h ids cut)
    (errors : ∀ i n, h n = .acquire i false → ∃ k, h k = .error i)
    {i n ok} (acq : h n = .acquire i ok) :
    let event := if ok then Event.exit i else Event.error i
    ∃ k, h k = event ∧ ∀ j, h j = event → j = k := by
  intro event
  have delivered : ∃ k, h k = event := by
    cases ok with
    | false => exact errors i n acq
    | true =>
      obtain ⟨_, _, _, _, k, _, e⟩ := completes a d fair closed
        (i := i) (n := n+1) ⟨n, by omega, acq⟩
      exact ⟨k, e⟩
  obtain ⟨k, e⟩ := delivered
  refine ⟨k, e, ?_⟩
  intro j eq
  apply d.once _ _ (eq.trans e.symm)
  · rw [eq]; cases ok <;> trivial
  · rw [eq]; cases ok <;> simp [event]

/-- A client whose continuation produces an answer after exit eventually
observes output under the same finite-workload service assumptions. -/
theorem output (a : Aligned run h) (d : Dispatch h) (fair : Service run h)
    (closed : Progress.Closed h ids cut) {answered : Nat → Prop}
    (submitted : ∃ i n, Success h i n ∧ Progress.Produces h answered i) :
    ∃ m, answered m := by
  obtain ⟨_, _, success, produces⟩ := submitted
  obtain ⟨m, _, _, _, exit⟩ := completes a d fair closed success
  obtain ⟨k, _, answer⟩ := produces m exit
  exact ⟨k, answer⟩

end Gates.TaskQueueCompletion
