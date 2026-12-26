-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import Std

/-!
# Preservation of application safety

A projected state can include the entire observable history. Retain every
observation relevant to the client's safety property, including errors and output.
-/

namespace Gates.Composition

variable {C A Id : Type}

/-- A finite sequence of zero or more `step` transitions from `initial` to the final state. -/
inductive Path (step : C → C → Prop) (initial : C) : C → Prop
  /-- The empty path ends at `initial`. -/
  | start : Path step initial initial
  /-- One further step from the current endpoint `x` to `y`. -/
  | next {x y} : Path step initial x → step x y → Path step initial y

/-- A path from `x` to `y` followed by a path from `y` to `z` gives a path from `x` to `z`. -/
theorem Path.append {step : C → C → Prop} {x y z}
    (p : Path step x y) (q : Path step y z) : Path step x z := by
  induction q with
  | start => exact p
  | next _ s ih => exact .next ih s

/-- A correspondence between concrete steps and finite reference executions under `project`.

An invisible step may match zero reference steps. Even infinitely many such steps
can preserve safety, so this correspondence alone gives no progress guarantee. -/
structure Simulation (step : C → C → Prop) (ref : A → A → Prop)
    (initial : C) (start : A) (project : C → A) where
  /-- The condition on concrete states under which each step must have a reference path. -/
  invariant : C → Prop
  -- The concrete initial state satisfies the invariant and projects to the reference initial state.
  base : invariant initial ∧ project initial = start
  -- Each step preserves the invariant and connects the projected states by a reference path.
  matchStep : ∀ {x y}, invariant x → step x y →
    invariant y ∧ Path ref (project x) (project y)

variable {step : C → C → Prop} {ref : A → A → Prop}
    {initial : C} {start : A} {project : C → A}

/-- Every reachable concrete state satisfies the simulation invariant and projects to a reachable reference state. -/
theorem projectPath (sim : Simulation step ref initial start project)
    {x} (path : Path step initial x) :
    sim.invariant x ∧ Path ref start (project x) := by
  induction path with
  | start => exact ⟨sim.base.1, by rw [sim.base.2]; exact .start⟩
  | next _ s ih =>
    obtain ⟨inv, p⟩ := sim.matchStep ih.1 s
    exact ⟨inv, ih.2.append p⟩

/-- If every reachable reference state is safe, so is the projection of each reachable concrete state. -/
theorem preservesSafety (sim : Simulation step ref initial start project)
    {SafePrefix : A → Prop} (safe : ∀ a, Path ref start a → SafePrefix a)
    {x} (path : Path step initial x) : SafePrefix (project x) :=
  safe _ (projectPath sim path).2

/-- If a constraint holds for every subset of holders, it holds for work confined to its reservations. -/
theorem protectedWork (valid : (Id → Prop) → Prop) (held executing : C → Id → Prop)
    (down : ∀ {a b : Id → Prop}, (∀ i, a i → b i) → valid b → valid a)
    (base : valid (held initial))
    (preserve : ∀ {x y}, step x y → valid (held x) → valid (held y))
    (inside : ∀ x i, executing x i → held x i)
    {x} (path : Path step initial x) : valid (executing x) := by
  apply down (inside x)
  induction path with
  | start => exact base
  | next _ s ih => exact preserve s ih

/-- A client safe under a restriction stays safe if each visible step matches an allowed reference step. -/
theorem restrictedSafety (allowed safe : A → Prop)
    (enforced : ∀ x, Path step initial x → allowed (project x))
    (base : project initial = start)
    (matchStep : ∀ x y, Path step initial x → step x y →
      project x = project y ∨ ref (project x) (project y))
    (client : ∀ a, Path (fun a b => ref a b ∧ allowed b) start a → safe a)
    {x} (path : Path step initial x) : safe (project x) := by
  apply client
  induction path with
  | start => rw [base]; exact .start
  | next prev act ih =>
    cases matchStep _ _ prev act with
    | inl eq => rw [← eq]; exact ih
    | inr s => exact .next ih ⟨s, enforced _ (.next prev act)⟩

end Gates.Composition
