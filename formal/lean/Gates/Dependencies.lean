-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import Gates.Composition

/-!
# Blocking and asynchronous dependencies

A cycle of operation dependencies can prevent completion without blocking a thread.
The deadlock theorems concern the threads required to satisfy each wait.
-/

namespace Gates.Dependencies

variable {Thread Condition Op : Type}

/-- A finite path from `start` on which `retained` holds at every state, including both endpoints. -/
inductive Register {State : Type} (step : State → State → Prop)
    (retained : State → Prop) (start : State) : State → Prop
  /-- The empty path requires `retained` at `start`. -/
  | startHere : retained start → Register step retained start start
  /-- An additional step whose destination still satisfies `retained`. -/
  | next {x y} : Register step retained start x → step x y → retained y →
      Register step retained start y

/-- From every contended state, acquisition can register and return while existing holders retain access.

This requires one such path. It leaves open whether every start call returns
and whether the request ever receives its enter completion. -/
def CanRegister {State : Type} (step : State → State → Prop)
    (contended retained registeredAndReturned : State → Prop) :=
  ∀ x, contended x → ∃ y, Register step retained x y ∧ registeredAndReturned y

/-- A snapshot of thread waits and the alternative ways to satisfy each condition.

Include every alternative when using the model to identify a deadlock. An
independent completion has a route requiring no thread to advance past its wait. -/
structure Waits (Thread Condition : Type) where
  /-- `blockedOn t c` holds when thread `t` must wait for condition `c` before continuing. -/
  blockedOn : Thread → Condition → Prop
  /-- `route c r` describes one way to satisfy `c` that needs the threads in `r` to advance past their waits. -/
  route : Condition → (Thread → Prop) → Prop

/-- Some nonempty group of threads is blocked on conditions that require progress within the group.

Each wait must have at least one route, and every route must require a member
to advance past its wait. A thread can depend on itself. -/
def CppDeadlock (w : Waits Thread Condition) :=
  ∃ group : Thread → Prop, (∃ t, group t) ∧ ∀ t, group t →
    ∃ c, w.blockedOn t c ∧ (∃ r, w.route c r) ∧
      ∀ r, w.route c r → ∃ u, r u ∧ group u

/-- If no thread blocks, even a cycle of asynchronous operations cannot be a C++ deadlock. -/
theorem noBlocking (w : Waits Thread Condition)
    (free : ∀ t c, ¬ w.blockedOn t c) : ¬ CppDeadlock w := by
  rintro ⟨_, ⟨t, ht⟩, closed⟩
  obtain ⟨c, b, _⟩ := closed t ht
  exact free t c b

/-- Deadlock is impossible if each wait has a route requiring only lower-ranked threads. -/
theorem ranked (w : Waits Thread Condition) (rank : Thread → Nat)
    (escape : ∀ t c, w.blockedOn t c →
      ∃ r, w.route c r ∧ ∀ u, r u → rank u < rank t) : ¬ CppDeadlock w := by
  rintro ⟨group, ⟨t, ht⟩, closed⟩
  induction t using (measure rank).wf.induction with
  | h t ih =>
    obtain ⟨c, b, _, stuck⟩ := closed t ht
    obtain ⟨r, hr, lower⟩ := escape t c b
    obtain ⟨u, hu, member⟩ := stuck r hr
    exact ih u (lower u hu) member

/-- Strictly decreasing operation ranks rule out a nonempty cycle of necessary dependencies. -/
theorem noOperationCycle (needs : Op → Op → Prop) (rank : Op → Nat)
    (lower : ∀ x y, needs x y → rank y < rank x) (x y : Op)
    (edge : needs x y) (back : Composition.Path needs y x) : False := by
  have bound : rank x ≤ rank y := by
    clear edge
    induction back with
    | start => exact Nat.le_refl _
    | next _ e ih => exact Nat.le_trans (Nat.le_of_lt (lower _ _ e)) ih
  exact Nat.not_lt_of_ge bound (lower _ _ edge)

end Gates.Dependencies
