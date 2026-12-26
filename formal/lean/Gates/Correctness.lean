-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import Gates.Composition
import Gates.Progress

/-!
# Application correctness

Combine safety of the reference application with progress of the gated execution.
-/

namespace Gates.Correctness

open Composition Progress GateProtocol

variable {Id : Type} {h : History Id} {ids : List Id} {cut : Nat}

/-- Given reference safety and the progress premises for an answer-producing request, an acceptable answer follows. -/
theorem correctness {C A Answer : Type} {step : C → C → Prop} {ref : A → A → Prop}
    {initial : C} {start : A} {project : C → A}
    (sim : Simulation step ref initial start project)
    (run : Nat → C) (beginRun : run 0 = initial)
    (event : C → C → Event Id)
    (advance : ∀ n, step (run n) (run (n+1)) ∧ event (run n) (run (n+1)) = h n)
    (output : A → Answer → Prop) (acceptable : Answer → Prop)
    (safe : ∀ a, Path ref start a → ∀ v, output a v → acceptable v)
    (law : Legal h) (s : Service h) (delivery : ExitDelivery h)
    (closed : Closed h ids cut)
    (submitted : ∃ i n, Success h i n ∧
      Produces h (fun k => ∃ v, output (project (run k)) v) i) :
    ∃ m v, output (project (run m)) v ∧ acceptable v := by
  have reachable (n : Nat) : Path step initial (run n) := by
    induction n with
    | zero => rw [beginRun]; exact .start
    | succ n ih => exact .next ih (advance n).1
  obtain ⟨m, v, result⟩ := applicationProgress law s delivery closed submitted
  have valid := preservesSafety sim (SafePrefix := fun a => ∀ v, output a v → acceptable v)
    safe (reachable m)
  exact ⟨m, v, result, valid v result⟩

end Gates.Correctness
