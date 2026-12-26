-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import Std

/-!
# Histories of a single gate

Each connected enter operation has a fresh identifier. The history interleaves
gate events with client and receiver actions. Event indices alone establish
no happens-before relationship.

All predicates at prefix length `n` describe the state just before event `n`.
-/

namespace Gates.GateProtocol

/-- A gate event, a client or receiver action, or an idle step. -/
inductive Event (Id : Type) where
  /-- `GATE-ACQUIRE` records whether request `i` succeeded. Admission may follow later. -/
  | acquire (i : Id) (success : Bool)
  /-- `GATE-ADMIT` reserves access for `i`, even if its enter callback has yet to run. -/
  | admit (i : Id)
  /-- `GATE-RELEASE` ends the reservation for `i` and selects the successors in `batch`. -/
  | release (i : Id) (batch : Id → Prop)
  /-- The enter receiver for `i` begins its value callback with the exit sender. -/
  | enter (i : Id)
  /-- The enter value callback for `i` returns. -/
  | returned (i : Id)
  /-- The client starts the exit operation for `i`, possibly inside its enter callback. -/
  | startExit (i : Id)
  /-- The exit receiver for `i` receives its value completion. -/
  | exit (i : Id)
  /-- The exit value callback for `i` returns. -/
  | exitReturned (i : Id)
  /-- The enter receiver for `i` receives an error completion. -/
  | error (i : Id)
  /-- A step with no gate or callback event. -/
  | idle

/-- A sequence of events for one gate. A finite execution can continue with `idle` forever. -/
abbrev History (Id : Type) := Nat → Event Id

variable {Id : Type} (h : History Id)

/-- `Seen h e n` holds iff `e` occurs among the first `n` events of `h`. -/
def Seen (e : Event Id) (n : Nat) := ∃ k < n, h k = e

/-- Request `i` has acquired successfully, whether or not it has been admitted. -/
def Success (i : Id) := Seen h (.acquire i true)

/-- Request `i` has received a reservation, possibly already released. -/
def Admitted (i : Id) := Seen h (.admit i)

/-- Request `i` has released its reservation, regardless of which successors it selected. -/
def Released (i : Id) (n : Nat) := ∃ batch, Seen h (.release i batch) n

/-- Request `i` succeeded and still awaits admission, even if a release has selected it. -/
def Waiting (i : Id) (n : Nat) := Success h i n ∧ ¬ Admitted h i n

/-- Request `i` currently holds a reservation. -/
def Holding (i : Id) (n : Nat) := Admitted h i n ∧ ¬ Released h i n

/-- Request `i` acquired successfully and has yet to release. -/
def Outstanding (i : Id) (n : Nat) := Success h i n ∧ ¬ Released h i n

/-- Every successful request has released. Exit callbacks may still be pending. -/
def Empty (n : Nat) := ∀ i, ¬ Outstanding h i n

variable {h} {i j : Id} {n m : Nat} {e : Event Id}

/-- An event seen in a prefix remains visible in every longer prefix. -/
theorem seenMono (a : Seen h e n) (le : n ≤ m) : Seen h e m := by
  obtain ⟨k, lt, eq⟩ := a
  exact ⟨k, Nat.lt_of_lt_of_le lt le, eq⟩

/-- A released request stays released in every longer prefix. -/
theorem releasedMono (a : Released h i n) (le : n ≤ m) : Released h i m := by
  obtain ⟨p, hp⟩ := a
  exact ⟨p, seenMono hp le⟩

/-- The safety obligations of the common gate protocol on every prefix of `h`.

These rules leave successor selection to the gate and impose no eventual delivery or release. -/
structure Legal (h : History Id) : Prop where
  -- Each identifier has at most one acquisition attempt, regardless of outcome.
  fresh : ∀ {i ok n}, h n = .acquire i ok → ∀ b, ¬ Seen h (.acquire i b) n
  -- Only a successful request still awaiting admission may enter.
  admit : ∀ {i n}, h n = .admit i → Waiting h i n
  -- The enter value callback may begin once, after admission.
  enter : ∀ {i n}, h n = .enter i → Admitted h i n ∧ ¬ Seen h (.enter i) n
  -- Only a failed request may receive an error, at most once.
  error : ∀ {i n}, h n = .error i → Seen h (.acquire i false) n ∧ ¬ Seen h (.error i) n
  -- A value callback can return only once and only after it begins.
  returned : ∀ {i n}, h n = .returned i → Seen h (.enter i) n ∧ ¬ Seen h (.returned i) n
  -- All successors selected together must be admitted before any of their enter callbacks begins.
  batchReady : ∀ {i p n m j}, h n = .release i p → p j → h m = .enter j →
    ∀ k, p k → Admitted h k m
  -- The client may start exit at most once, after the enter value callback begins.
  startExit : ∀ {i n}, h n = .startExit i → Seen h (.enter i) n ∧ ¬ Seen h (.startExit i) n
  -- Only a holder whose exit has started may release. Each selected successor must be waiting.
  release : ∀ {i p n}, h n = .release i p →
    Holding h i n ∧ Seen h (.startExit i) n ∧ ∀ j, p j → Waiting h j n
  -- While any selected successor awaits admission, no release or outside admission may intervene.
  handoff : ∀ {i p n m j}, h n = .release i p → n < m → p j → ¬ Admitted h j m →
    (∀ k q, h m ≠ .release k q) ∧ (∀ k, h m = .admit k → p k)
  -- Exit completion may occur once, after release and the return of every selected enter callback.
  exit : ∀ {i n}, h n = .exit i → ¬ Seen h (.exit i) n ∧
    ∃ p, Seen h (.release i p) n ∧ ∀ j, p j → Seen h (.returned j) n
  -- Each exit callback may return once, after delivery.
  exitReturned : ∀ {i n}, h n = .exitReturned i →
    Seen h (.exit i) n ∧ ¬ Seen h (.exitReturned i) n

variable (law : Legal h)
include law

/-- Every admission in a legal history follows a successful acquisition by the same request. -/
theorem admittedSuccess (a : Admitted h i n) : Success h i n := by
  obtain ⟨k, lt, eq⟩ := a
  exact seenMono (law.admit eq).1 (Nat.le_of_lt lt)

/-- Every release in a legal history follows admission of the same request. -/
theorem releasedAdmitted (r : Released h i n) : Admitted h i n := by
  obtain ⟨_, k, lt, eq⟩ := r
  exact seenMono (law.release eq).1.1 (Nat.le_of_lt lt)

/-- A request is outstanding iff it is waiting or holding a reservation. The two states are disjoint. -/
theorem conservation (i : Id) (n : Nat) :
    (Outstanding h i n ↔ Waiting h i n ∨ Holding h i n) ∧
    ¬ (Waiting h i n ∧ Holding h i n) := by
  have success := admittedSuccess (i := i) (n := n) law
  have admitted := releasedAdmitted (i := i) (n := n) law
  unfold Outstanding Waiting Holding
  grind

/-- A gate is empty exactly when it has neither waiters nor holders. -/
theorem emptyIff (n : Nat) :
    Empty h n ↔ ∀ i, ¬ Waiting h i n ∧ ¬ Holding h i n := by
  simp only [Empty, (conservation law _ n).1, not_or]

/-- Every successful request is waiting, holds a reservation or has released it. These cases are disjoint. -/
theorem partition (i : Id) (n : Nat) :
    (Success h i n ↔ Waiting h i n ∨ Holding h i n ∨ Released h i n) ∧
    ¬ (Waiting h i n ∧ Holding h i n) ∧
    ¬ (Waiting h i n ∧ Released h i n) ∧ ¬ (Holding h i n ∧ Released h i n) := by
  have split := conservation law i n
  have rel := releasedAdmitted (i := i) (n := n) law
  have adm := admittedSuccess (i := i) (n := n) law
  unfold Outstanding at split
  grind

/-- Failed acquisition excludes success, admission and release. -/
theorem failed (a : Seen h (.acquire i false) n) :
    ¬ Success h i n ∧ ¬ Admitted h i n ∧ ¬ Released h i n := by
  have no : ¬ Success h i n := by
    obtain ⟨k, _, hk⟩ := a
    rintro ⟨l, _, hl⟩
    by_cases lt : k < l
    · exact law.fresh hl false ⟨k, lt, hk⟩
    by_cases gt : l < k
    · exact law.fresh hk true ⟨l, gt, hl⟩
    have : k = l := by omega
    subst l
    simp [hk] at hl
  have noAdmit : ¬ Admitted h i n := fun adm => no (admittedSuccess law adm)
  exact ⟨no, noAdmit, fun rel => noAdmit (releasedAdmitted law rel)⟩

/-- A handoff permits no other release or outside admission while a successor is pending. -/
theorem uninterrupted {p} (r : h n = .release i p) (later : n < m)
    (chosen : p j) (pending : ¬ Admitted h j m) :
    ∀ k, (Released h k m ↔ Released h k (n + 1)) ∧
      (Admitted h k m → Admitted h k (n + 1) ∨ p k) := by
  intro k
  constructor
  · refine ⟨?_, fun old => releasedMono old later⟩
    rintro ⟨q, t, lt, eq⟩
    by_cases early : t ≤ n
    · exact ⟨q, t, by omega, eq⟩
    have openAt : ¬ Admitted h j t := fun a => pending (seenMono a (Nat.le_of_lt lt))
    exact False.elim ((law.handoff r (by omega : n < t) chosen openAt).1 k q eq)
  · rintro ⟨t, lt, eq⟩
    by_cases early : t ≤ n
    · exact .inl ⟨t, by omega, eq⟩
    have openAt : ¬ Admitted h j t := fun a => pending (seenMono a (Nat.le_of_lt lt))
    exact .inr ((law.handoff r (by omega : n < t) chosen openAt).2 k eq)

/-- A selected successor stays outstanding up to its admission. -/
theorem selected {p} (r : h n = .release i p) (later : n < m)
    (chosen : p j) (pending : ¬ Admitted h j m) : Outstanding h j m :=
  ⟨seenMono ((law.release r).2.2 j chosen).1 (Nat.le_of_lt later),
   fun rel => pending (releasedAdmitted law rel)⟩

/-- Before exit delivery, the enter callbacks for all successors selected by that release have returned. -/
theorem exitOrder {p} (r : h n = .release i p) (done : h m = .exit i)
    (chosen : p j) : Seen h (.returned j) m := by
  obtain ⟨q, ⟨k, _, hk⟩, all⟩ := (law.exit done).2
  have eq : n = k := by
    by_cases lt : n < k
    · exact False.elim ((law.release hk).1.2 ⟨p, n, lt, r⟩)
    by_cases gt : k < n
    · exact False.elim ((law.release r).1.2 ⟨q, k, gt, hk⟩)
    omega
  subst k
  rw [r] at hk
  cases hk
  exact all j chosen

omit law in
/-- If release synchronizes with admission, work ordered before release happens before work ordered after admission. -/
theorem workOrder {E : Type} {hb sw : E → E → Prop} {a r d b : E}
    (trans : ∀ {x y z}, hb x y → hb y z → hb x z)
    (sync : ∀ {x y}, sw x y → hb x y)
    (before : hb a r) (edge : sw r d) (after : hb d b) : hb a b :=
  trans (trans before (sync edge)) after

end Gates.GateProtocol
