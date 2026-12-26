-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import Gates.GateProtocol

/-!
# Progress of gate requests and applications

Separate the conditions for draining outstanding requests from those for
delivering exit completions and producing an application result.
-/

namespace Gates.Progress

open GateProtocol

variable {Id : Type} {h : History Id}

/-- A goal is reached if, whenever it is unmet, a well-founded rank eventually falls below its current value. -/
theorem reachesGoal {α : Type} {lt : α → α → Prop} (wf : WellFounded lt)
    (rank : Nat → α) (goal : Nat → Prop) (start : Nat)
    (decrease : ∀ n, start ≤ n → ¬ goal n → ∃ m, n < m ∧ lt (rank m) (rank n)) :
    ∃ n, start ≤ n ∧ goal n := by
  suffices ∀ a n, rank n = a → start ≤ n → ∃ m, start ≤ m ∧ goal m from
    this _ start rfl (Nat.le_refl _)
  intro a
  induction a using wf.induction with
  | h a ih =>
    intro n eq le
    by_cases done : goal n
    · exact ⟨n, le, done⟩
    obtain ⟨m, later, less⟩ := decrease n le done
    rw [eq] at less
    exact ih _ less m rfl (by omega)

/-- Progress obligations on the gate, scheduler and client through release.

These permit unfair selection among waiters. Delivery of the exit completion
is a separate obligation, `ExitDelivery`. -/
structure Service (h : History Id) : Prop where
  -- When work is outstanding and nobody holds the gate, some request eventually holds it.
  admit : ∀ n, ¬ Empty h n → (∀ i, ¬ Holding h i n) →
    ∃ m ≥ n, ∃ i, Holding h i m
  -- Every admitted request eventually receives its enter value callback.
  deliver : ∀ i n, Admitted h i n → ∃ m ≥ n, Seen h (.enter i) m
  -- After enter delivery the client eventually starts exit, possibly before the callback returns.
  client : ∀ i n, Seen h (.enter i) n → ∃ m ≥ n, Seen h (.startExit i) m
  -- Every started exit eventually releases its reservation.
  release : ∀ i n, Seen h (.startExit i) n → ∃ m ≥ n, Released h i m

/-- Each release eventually leads to exit completion, possibly after the gate becomes empty. -/
def ExitDelivery (h : History Id) :=
  ∀ i n, Released h i n → ∃ m ≥ n, Seen h (.exit i) m

/-- Under the service assumptions, outstanding work leads to a new release even if requests keep arriving. -/
theorem systemProgress (s : Service h) (n : Nat) (busy : ¬ Empty h n) :
    ∃ m > n, ∃ i, Released h i m ∧ ¬ Released h i n := by
  have holder : ∃ k ≥ n, ∃ i, Holding h i k := by
    by_cases any : ∃ i, Holding h i n
    · exact ⟨n, Nat.le_refl _, any⟩
    exact s.admit n busy (fun i a => any ⟨i, a⟩)
  obtain ⟨k, nk, i, a, pending⟩ := holder
  obtain ⟨l, _, enter⟩ := s.deliver i k a
  obtain ⟨p, _, finish⟩ := s.client i l enter
  obtain ⟨m, _, r⟩ := s.release i p finish
  have later : k < m := Nat.lt_of_not_ge (fun le => pending (releasedMono r le))
  exact ⟨m, by omega, i, r, fun old => pending (releasedMono old nk)⟩

/-- The set of successful requests is fixed and finite from prefix `cut` onward.

Failed attempts can still occur. The list `ids` may contain duplicates. -/
structure Closed (h : History Id) (ids : List Id) (cut : Nat) : Prop where
  -- At and after `cut`, membership in `ids` is equivalent to successful acquisition.
  fixed : ∀ n, cut ≤ n → ∀ i, Success h i n ↔ i ∈ ids

open Classical in
/-- The number of entries in `ids` still unreleased at prefix `n`, counting duplicates. -/
noncomputable def remaining (h : History Id) (ids : List Id) (n : Nat) :=
  (ids.filter (fun i => decide (¬ Released h i n))).length

/-- The unreleased count for a fixed list never increases. It drops when a listed request first releases. -/
private theorem drops (ids : List Id) (n m : Nat) (le : n ≤ m) :
    remaining h ids m ≤ remaining h ids n ∧
    ((∃ i ∈ ids, Released h i m ∧ ¬ Released h i n) →
      remaining h ids m < remaining h ids n) := by
  classical
  unfold remaining
  induction ids with
  | nil => simp
  | cons i ids ih =>
    have mono := @releasedMono Id h i n m
    by_cases rm : Released h i m <;> by_cases rn : Released h i n
    all_goals simp [rm, rn] at *
    all_goals grind

variable {ids : List Id} {cut : Nat}

/-- With service and finitely many successful requests, the gate eventually becomes and stays empty. -/
theorem drains (law : Legal h) (s : Service h) (closed : Closed h ids cut) :
    ∃ n ≥ cut, ∀ m ≥ n, Empty h m := by
  obtain ⟨n, le, empty⟩ := reachesGoal Nat.lt_wfRel.wf (remaining h ids) (Empty h) cut (by
    intro n le busy
    obtain ⟨m, lt, i, r, fresh⟩ := systemProgress s n busy
    have mem := (closed.fixed m (by omega) i).mp (admittedSuccess law (releasedAdmitted law r))
    exact ⟨m, lt, (drops ids n m (Nat.le_of_lt lt) (h := h)).2 ⟨i, mem, r, fresh⟩⟩)
  refine ⟨n, le, ?_⟩
  intro m later i out
  have mem := (closed.fixed m (by omega) i).mp out.1
  exact empty i ⟨(closed.fixed n le i).mpr mem, fun r => out.2 (releasedMono r later)⟩

/-- With service and exit delivery, each of finitely many successful requests eventually completes its exit. -/
theorem individual (law : Legal h) (s : Service h) (delivery : ExitDelivery h)
    (closed : Closed h ids cut)
    {i n} (a : Success h i n) :
    ∃ m ≥ n, Admitted h i m ∧ Released h i m ∧ Seen h (.exit i) m := by
  obtain ⟨k, _, empty⟩ := drains law s closed
  have r : Released h i (max k n) := by
    apply Classical.byContradiction
    intro pending
    exact empty _ (Nat.le_max_left k n) i ⟨seenMono a (Nat.le_max_right k n), pending⟩
  obtain ⟨m, le, done⟩ := delivery i _ r
  have rel := releasedMono r le
  exact ⟨m, by omega, releasedAdmitted law rel, rel, done⟩

/-- Every prefix that includes exit delivery for `i` has an extension where `answered` holds.

If `answered` records that output has appeared, a later continuation may supply it.
If it describes a transient event, that event must recur arbitrarily late after exit delivery. -/
def Produces (h : History Id) (answered : Nat → Prop) (i : Id) :=
  ∀ n, Seen h (.exit i) n → ∃ m ≥ n, answered m

/-- Under finite workload, service and exit delivery assumptions, an answer-producing request yields output. -/
theorem applicationProgress (law : Legal h) (s : Service h) (delivery : ExitDelivery h)
    (closed : Closed h ids cut)
    {answered : Nat → Prop} (submitted : ∃ i n, Success h i n ∧ Produces h answered i) :
    ∃ m, answered m := by
  obtain ⟨i, n, success, produce⟩ := submitted
  obtain ⟨k, _, _, _, exit⟩ := individual law s delivery closed success
  obtain ⟨m, _, answer⟩ := produce k exit
  exact ⟨m, answer⟩

end Gates.Progress
