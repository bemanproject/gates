-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import Gates.SerialGate

/-!
# Serial queue reservation refinement

A nonempty list records the holder first, then the intrusive stack in pop order.
The holder is proof information. Its node need not survive the enter callback.
A commit records one queue decision and its paper events, before callback delivery.
-/

namespace Gates.TaskQueue

open GateProtocol GateTransitions

variable {Id : Type} {spec : Id → Prop} {q r : List Id} {events : List (Event Id)}

/-- The atomic pointer distinguishes idle, reserved without waiters, and a waiter head. -/
inductive Head (Id : Type) where
  | idle
  | occupied
  | waiter (i : Id)

/-- Encode the queue without exposing the holder's identity. -/
def head : List Id → Head Id
  | [] => .idle
  | [_] => .occupied
  | _ :: i :: _ => .waiter i

/-- At commit boundaries every selected request is already admitted. -/
def project : List Id → State Id
  | [] => initial
  | i :: ws => ⟨fun j => j = i, fun j => j ∈ ws, fun _ => False⟩

/-- The idle marker agrees with the paper's empty test, including after a handoff. -/
theorem idleIff (q : List Id) : head q = .idle ↔ ¬ Terminates (project q) := by
  match q with
  | [] => simp [head, project, initial, Terminates]
  | i :: ws =>
    have busy : Terminates (project (i :: ws)) := ⟨i, Or.inl rfl⟩
    cases ws <;> simp [head, busy]

/-- Queue decisions. A caller supplies a fresh id. Only the holder may release.
The event list preserves the order of the paper events within a single CAS. -/
inductive Commit (spec : Id → Prop) : List Id → List (Event Id) → List Id → Prop where
  | reserve (i) : Commit spec [] [.acquire i true, .admit i] [i]
  | push (h ws i) (ordinary : ¬ spec i) (fresh : i ∉ h :: ws) :
      Commit spec (h :: ws) [.acquire i true] (h :: i :: ws)
  | busy (h ws i) (attempt : spec i) (fresh : i ∉ h :: ws) :
      Commit spec (h :: ws) [.acquire i false] (h :: ws)
  | clear (h) : Commit spec [h] [.release h (fun _ => False)] []
  | handoff (h i ws) : Commit spec (h :: i :: ws) [.release h (· = i), .admit i] (i :: ws)

/-- Each successful acquisition adds one outstanding request. A release removes
only its holder, and a failed try leaves every outstanding request unchanged. -/
theorem conservation (distinct : q.Nodup) (act : Commit spec q events r) (j : Id) :
    j ∈ r ↔ (j ∈ q ∨ Event.acquire j true ∈ events) ∧
      ¬ ∃ p, Event.release j p ∈ events := by
  cases act <;> simp_all [List.nodup_cons] <;> grind

/-- Finite sequences of reservation steps, retaining intermediate promises. -/
inductive Steps (spec : Id → Prop) : State Id → List (Event Id) → State Id → Prop where
  | nil (s) : Steps spec s [] s
  | cons {s t u e es} (first : Step (SerialGate.calls spec) (fun _ => False) s e t)
      (rest : Steps spec t es u) : Steps spec s (e :: es) u

private theorem finish {s t : State Id} (eq : s = t) : Steps spec s [] t :=
  eq ▸ Steps.nil s

private theorem unavailable (spec : Id → Prop) (h i : Id) (ws : List Id) :
    ¬ Eligible (SerialGate.calls spec) (fun _ => False) (project (h :: ws)) i := by
  have busy : Terminates (project (h :: ws)) := ⟨h, Or.inl rfl⟩
  simp [Eligible, busy]

private theorem stateEq {s t : State Id} (held : ∀ i, s.held i ↔ t.held i)
    (waiting : ∀ i, s.waiting i ↔ t.waiting i) (owed : ∀ i, s.owed i ↔ t.owed i) : s = t := by
  cases s; cases t
  congr 1 <;> funext i <;> apply propext
  · exact held i
  · exact waiting i
  · exact owed i

/-- Each queue decision implements the serial paper steps. In particular, popping
the last waiter reserves it without an intervening idle acquisition opportunity. -/
theorem commitRefines (distinct : q.Nodup) (act : Commit spec q events r) :
    Steps spec (project q) events (project r) := by
  cases act with
  | reserve i =>
    have ok : Eligible (SerialGate.calls spec) (fun _ => False) (project []) i := by
      simp [Eligible, project, initial, Terminates]
    refine .cons (.acquire _ _ (fun _ => ok)) (.cons (.admit _ _ (.inr ⟨rfl, ok⟩)) ?_)
    apply finish
    apply stateEq <;> simp [enqueue, grant, project, initial] <;> grind
  | push h ws i ordinary fresh =>
    refine .cons (.acquire _ _ (fun hi => (ordinary hi).elim)) ?_
    apply finish
    apply stateEq <;> simp [enqueue, project, Eligible, Terminates, SerialGate.calls] <;> grind
  | busy h ws i attempt fresh =>
    exact .cons (.busy _ _ attempt (unavailable spec h i ws)) (.nil _)
  | clear h =>
    have sel : Selection (SerialGate.calls spec) (project [h]) h (fun _ => False) := by
      constructor <;> simp [project, Compatible, Reserved, leave]
    refine .cons (.release _ _ _ (by rfl) sel) ?_
    apply finish
    apply stateEq <;> simp [leave, project, initial] <;> grind
  | handoff h i ws =>
    have sel : Selection (SerialGate.calls spec) (project (h :: i :: ws)) h (· = i) := by
      constructor <;> simp [project, Compatible, Reserved, leave]
    refine .cons (.release _ _ _ (by rfl) sel) (.cons (.admit _ _ (.inr rfl)) ?_)
    apply finish
    apply stateEq <;> simp [leave, grant, project] <;> grind

/-- A finite execution, beginning with an idle queue. -/
inductive Prefix (spec : Id → Prop) : List (Event Id) → List Id → Prop where
  | empty : Prefix spec [] []
  | next {es q batch r} (prior : Prefix spec es q) (act : Commit spec q batch r)
      (fresh : ∀ i ok, Event.acquire i ok ∈ batch → ∀ prev, Event.acquire i prev ∉ es) :
      Prefix spec (es ++ batch) r

/-- No reachable list contains a duplicate waiter or its own holder. -/
theorem distinct (run : Prefix spec events q) : q.Nodup := by
  induction run with
  | empty => exact .nil
  | next _ act _ ih =>
    cases act <;> simp_all [List.nodup_cons] <;> grind

private theorem appendSteps {s t u : State Id} {es fs : List (Event Id)}
    (left : Steps spec s es t) (right : Steps spec t fs u) :
    Steps spec s (es ++ fs) u := by
  induction left with
  | nil => exact right
  | cons first _ ih => exact .cons first (ih right)

/-- Every finite queue prefix has a serial reservation trace with exactly
the recorded acquisition outcomes and successor choices. -/
theorem refines (run : Prefix spec events q) :
    Steps spec initial events (project q) := by
  induction run with
  | empty => exact .nil _
  | next prior act _ ih => exact appendSteps ih (commitRefines (distinct prior) act)

/-- The selected waiter has the only reservation even at the intermediate
paper state where release has happened and admission is still owed. -/
theorem handoffReserved (h i : Id) (ws : List Id) (j : Id) :
    Reserved (leave (project (h :: i :: ws)) h (· = i)) j ↔ j = i := by
  simp [Reserved, leave, project]

private theorem releaseRequiresSuccess (run : Prefix spec events q) (j : Id) :
    (j ∈ q ∨ ∃ p, Event.release j p ∈ events) → Event.acquire j true ∈ events := by
  induction run with
  | empty => simp
  | @next es before batch after prior act _ ih =>
    rw [conservation (distinct prior) act]
    simp only [List.mem_append]
    have held : ∀ p, Event.release j p ∈ batch → j ∈ before := by
      cases act <;> simp <;> grind
    grind

/-- At every commit boundary the queue contains exactly the successful
requests that have yet to release, including a successor awaiting its callback. -/
theorem outstanding (run : Prefix spec events q) (j : Id) :
    j ∈ q ↔ Event.acquire j true ∈ events ∧ ¬ ∃ p, Event.release j p ∈ events := by
  induction run with
  | empty => simp
  | next prior act fresh ih =>
    rw [conservation (distinct prior) act, ih]
    have past := releaseRequiresSuccess prior j
    simp only [List.mem_append]
    grind

end Gates.TaskQueue
