-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import Gates.SharedSerialGate

/-!
# Clients of either gate

Thread waits are extra observations. Event order alone supplies no
synchronization edges. The counter uses two writes, no other modifiers,
and explicit visibility assumptions for its reads.
-/

namespace Gates.GateClient

open GateProtocol GateTransitions

variable {Id : Type} {h : History Id} {b : Nat → Id → Prop}
    {c : Calls Id} {join : State Id → Prop}

/-- On either gate, later admission of a distinct conflicting request requires the
earlier one to have released. This is a prefix order, independent of memory visibility. -/
theorem conflictsSeparate (run : Run c join h b) {i j : Id} {n m : Nat}
    (different : i ≠ j) (writer : ¬ (c.reader i ∧ c.reader j))
    (first : h n = .admit i) (second : h m = .admit j) (lt : n < m) :
    Released h i m := by
  apply Classical.byContradiction
  intro no
  have act := run.step m
  rw [second] at act
  have promised : b m j := by
    generalize snapshot h b (m+1) = t at act
    cases act with
    | admit _ owed => exact owed
    | other _ quiet => contradiction
  exact ((invariant run m).fits i j (.inl ⟨⟨n, lt, first⟩, no⟩) (.inr promised)).elim different writer

/-- Order two work events through a release-to-admission synchronization edge.
For serial owners the next admission gets this edge by G14. Shared owners need
a path for every conflicting pair, including readers outside the chosen batch. -/
theorem orderedWork {E : Type} {hb sw : E → E → Prop} {a r d z : E}
    (trans : ∀ {x y w}, hb x y → hb y w → hb x w)
    (sync : ∀ {x y}, sw x y → hb x y)
    (before : hb a r) (edge : sw r d ∨ hb r d) (after : hb d z) : hb a z := by
  rcases edge with direct | path
  · exact workOrder trans sync before direct after
  · exact trans (trans before path) after

/-- Two increments start from zero. Each read observes the other job's write
if it happened before the read and zero otherwise. The final observer reads
the last visible write. These visibility laws require client synchronization. -/
structure Counter (h : History Id) (a d : Id) where
  /-- Read positions for the two increments. -/
  readAt : Id → Nat
  /-- Position of the update ending the increment. -/
  writeAt : Id → Nat
  /-- Value stored by each update. -/
  value : Id → Nat
  /-- Happens-before on the client events. -/
  hb : Nat → Nat → Prop
  -- Increments stay within their reservations.
  inside : ∀ i, i = a ∨ i = d → ∀ n, readAt i ≤ n → n ≤ writeAt i → Holding h i n
  -- Each write follows the corresponding read.
  order : ∀ i, readAt i ≤ writeAt i
  -- The second increment observes the first one.
  visible : ∀ i j, (i = a ∧ j = d ∨ i = d ∧ j = a) →
    writeAt i < readAt j → hb (writeAt i) (readAt j)
  -- A happens-before edge respects the execution order.
  forward : ∀ x y, hb x y → x < y
  -- There are no other writes to the counter.
  update : ∀ i j, (i = a ∧ j = d ∨ i = d ∧ j = a) →
    (hb (writeAt j) (readAt i) → value i = value j + 1) ∧
    (¬ hb (writeAt j) (readAt i) → value i = 1)

/-- A read of the final result requires both writes to happen before it.
Multiple observers may use the same pair of writes. -/
def Observes {a d : Id} (counter : Counter h a d) (atRead answer : Nat) :=
  counter.hb (counter.writeAt a) atRead ∧ counter.hb (counter.writeAt d) atRead ∧
  answer = (if counter.writeAt a < counter.writeAt d then counter.value d else counter.value a)

/-- Two exclusive increments give every synchronized final observer two, in either order. -/
theorem correctAnswer (run : Run c join h b) {a d : Id} (distinct : a ≠ d)
    (exclusive : ¬ c.reader a ∧ ¬ c.reader d) (job : Counter h a d)
    {k answer : Nat} (read : Observes job k answer) : answer = 2 := by
  have ra := job.order a
  have rd := job.order d
  have separate : job.writeAt a < job.readAt d ∨ job.writeAt d < job.readAt a := by
    apply Classical.byContradiction
    intro overlap
    let n := max (job.readAt a) (job.readAt d)
    have ha := job.inside a (.inl rfl) n (by unfold n; omega) (by unfold n; omega)
    have hd := job.inside d (.inr rfl) n (by unfold n; omega) (by unfold n; omega)
    exact ((invariant run n).fits a d (.inl ha) (.inl hd)).elim distinct (fun r => exclusive.1 r.1)
  have ad := job.update a d (.inl ⟨rfl, rfl⟩)
  have da := job.update d a (.inr ⟨rfl, rfl⟩)
  rw [read.2.2]
  rcases separate with lt | lt
  · rw [ite_eq_left (by omega), da.1 (job.visible a d (.inl ⟨rfl, rfl⟩) lt),
      ad.2 (fun rev => by have := job.forward _ _ rev; omega)]
  · rw [ite_eq_right (by omega), ad.1 (job.visible d a (.inr ⟨rfl, rfl⟩) lt),
      da.2 (fun rev => by have := job.forward _ _ rev; omega)]

/-- Under finite service, both increments finish. If their continuation submits
an ordinary observer and its receiver reports a synchronized read, two is reported. -/
theorem eventuallyTwo (run : Run c join h b) (fair : Service h b)
    (delivery : Progress.ExitDelivery h) {ids : List Id} {cut : Nat}
    (closed : Progress.Closed h ids cut) {a d last : Id} (distinct : a ≠ d)
    (exclusive : ¬ c.reader a ∧ ¬ c.reader d) (job : Counter h a d)
    {n : Nat} (one : Success h a n) (two : Success h d n)
    (submit : ∀ m, Seen h (.exit a) m → Seen h (.exit d) m →
      ∃ k ok, h k = .acquire last ok ∧ Seen h (.exit a) k ∧ Seen h (.exit d) k)
    (ordinary : ¬ c.speculative last) (reports : Nat → Nat → Prop)
    (report : ∀ m, Seen h (.exit last) m → ∃ k answer, Observes job k answer ∧ reports m answer) :
    ∃ m, reports m 2 := by
  obtain ⟨i, _, _, _, x⟩ := completes run fair delivery closed one
  obtain ⟨j, _, _, _, y⟩ := completes run fair delivery closed two
  obtain ⟨k, ok, eq, _, _⟩ := submit (max i j) (seenMono x (Nat.le_max_left i j))
    (seenMono y (Nat.le_max_right i j))
  have act := run.step k
  rw [eq] at act
  have success := (decision act).1.mpr (fun bad => False.elim (ordinary bad))
  subst ok
  have acquired : Success h last (k+1) := ⟨k, by omega, eq⟩
  obtain ⟨m, _, _, _, done⟩ := completes run fair delivery closed acquired
  obtain ⟨r, value, read, output⟩ := report m done
  exact ⟨m, correctAnswer run distinct exclusive job read ▸ output⟩

/-- Strictly decreasing gate ranks for nested acquisitions exclude cycles of
these dependencies alone. Callback and scheduler dependencies require separate checks. -/
theorem orderedNesting {Gate : Type} (gate : Id → Gate) (rank : Gate → Nat)
    (needs : Id → Id → Prop)
    (ordered : ∀ x y, needs x y → rank (gate y) < rank (gate x))
    (x y : Id) (edge : needs x y) (back : Composition.Path needs y x) : False :=
  Dependencies.noOperationCycle needs (fun i => rank (gate i)) ordered x y edge back

end Gates.GateClient
