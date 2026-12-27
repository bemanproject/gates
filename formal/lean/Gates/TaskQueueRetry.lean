-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import Gates.TaskQueueProgress

/-!
# Scheduling one weak compare-exchange loop

Index attempts by the time of the comparison. The first attempt uses a
load. Each failure supplies the expected value for the next comparison.
Other callers may take arbitrarily many steps between these attempts.
-/

namespace Gates.TaskQueueRetry

open TaskQueueProgress

variable {Id Addr : Type} [DecidableEq Addr] {addr : Id → Addr} {spec : Id → Prop}
    {run : Schedule addr spec} {start : Nat} {done : Nat → Prop}

/-- One caller's local view of the shared schedule. A scheduled comparison
either commits or refreshes the observation for a strictly later attempt.
The atomic progress assumption excludes a suffix of only spurious failures. -/
structure Loop (run : Schedule addr spec) (start : Nat) (done : Nat → Prop) where
  attempt : Nat → Nat → Prop
  spurious : Nat → Prop
  first : ∃ load cas, start ≤ load ∧ attempt load cas
  order : ∀ l k, attempt l k → l ≤ k
  failed : ∀ l k, attempt l k → ¬ done k → run.events k = []
  matchCommits : ∀ l k, attempt l k → ¬ spurious k →
    (run.memory l).top = (run.memory k).top → done k
  retry : ∀ l k, attempt l k → ¬ done k → ∃ j > k, attempt k j
  atomic : ∀ cut, (∀ n ≥ cut, ∃ l k, n ≤ l ∧ attempt l k) →
    ∃ l k, cut ≤ l ∧ attempt l k ∧ ¬ spurious k

/-- If the caller has not committed, each failed comparison advances its
observation past any fixed cutoff, even under continuous interference. -/
theorem refreshed (loop : Loop run start done) (pending : ∀ k ≥ start, ¬ done k)
    (cut : Nat) : ∃ l k, start ≤ l ∧ cut ≤ l ∧ loop.attempt l k := by
  induction cut with
  | zero =>
    obtain ⟨l, k, le, a⟩ := loop.first
    exact ⟨l, k, le, Nat.zero_le _, a⟩
  | succ n ih =>
    obtain ⟨l, k, le, hn, a⟩ := ih
    have order := loop.order l k a
    obtain ⟨j, lt, b⟩ := loop.retry l k a (pending k (by omega))
    obtain ⟨m, _, c⟩ := loop.retry k j b (pending j (by omega))
    exact ⟨j, m, by omega, by omega, c⟩

/-- Scheduling the initial load and every retry suffices for eventual
commitment under finite interference and atomic progress. -/
theorem commits (loop : Loop run start done) {cut : Nat}
    (finite : ∀ k ≥ cut, start ≤ k → Update run k → ∃ m, start ≤ m ∧ m ≤ k ∧ done m) :
    ∃ k ≥ start, done k := by
  apply Classical.byContradiction
  intro never
  have pending : ∀ k ≥ start, ¬ done k := fun k le ok => never ⟨k, le, ok⟩
  apply never
  apply retryProgress run _ finite
  intro n _
  obtain ⟨l, k, le, a, genuine⟩ := loop.atomic n (by
    intro m _
    obtain ⟨l, k, _, hm, a⟩ := refreshed loop pending m
    exact ⟨l, k, hm, a⟩)
  exact .inr ⟨l, k, le, loop.order l k a, loop.matchCommits l k a genuine⟩

end Gates.TaskQueueRetry
