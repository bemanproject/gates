-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import Gates.TaskQueueProgress

/-!
# Serial queue decisions with callback events

Use one clock for the queue and receivers. When a CAS emits two paper
events, the second tick is silent in the queue. Callback ticks are silent
as well. Alignment matches event labels and timing. The agreement between
the queue and the paper's reservation state is derived from these observations.
-/

namespace Gates.TaskQueueHistory

open GateProtocol GateTransitions TaskQueue TaskQueueProgress AtomicTaskQueue

variable {Id Addr : Type} [DecidableEq Addr] {addr : Id → Addr} {spec : Id → Prop}
    {run : Schedule addr spec} {h : History Id}

/-- The only gap inside a decision is the tick immediately before admission. -/
def promise (h : History Id) (n : Nat) (i : Id) := h n = .admit i

/-- Intermediate reservation state after selecting a successor or taking an idle gate. -/
def middle (spec : Id → Prop) (s : State Id) : Event Id → State Id
  | .acquire i true => enqueue s i (Eligible (SerialGate.calls spec) (fun _ => False) s i)
  | .release i p => leave s i p
  | _ => s

/-- A callback or client action does not change the reservation snapshot. -/
def Quiet : Event Id → Prop
  | .acquire .. | .admit .. | .release .. => False
  | _ => True

/-- The selected task is still a waiter at the intermediate tick. -/
def view (q : List Id) : Event Id → State Id
  | .admit i => ⟨fun _ => False, fun j => j ∈ q, fun j => j = i⟩
  | _ => project q

/-- Only the second tick of a decision can record an admission. -/
def Boundary (e : Event Id) := ∀ i, e ≠ .admit i

private theorem boundary {e : Event Id} (ok : Boundary e) (q : List Id) :
    view q e = project q := by
  cases e <;> simp_all [Boundary, view]

/-- Each observation is a local action, a single decision, or one of the
two ticks of a decision with immediate admission. -/
inductive Tick (run : Schedule addr spec) (h : History Id) : Nat → Prop where
  | localStep (n) (silent : run.events n = []) (quiet : Quiet (h n))
      (next : Boundary (h (n+1))) : Tick run h n
  | single (n) (events : run.events n = [h n])
      (next : Boundary (h (n+1))) : Tick run h n
  | pair (n k) (tick : k = n ∨ k = n+1)
      (events : run.events n = [h n, h (n+1)]) (silent : run.events (n+1) = [])
      (next : Boundary (h (n+2))) : Tick run h k

/-- The queue starts idle. Each request uses a fresh identity, including
when its storage is recycled. Each decision emits its events in order. -/
structure Aligned (run : Schedule addr spec) (h : History Id) : Prop where
  idle : (run.memory 0).top = .idle
  empty : run.queue 0 = []
  fresh : ∀ {i ok n}, h n = .acquire i ok → ∀ b, ¬ Seen h (.acquire i b) n
  tick : ∀ n, Tick run h n

/-- Every nonempty decision in the schedule implements a logical queue commit. -/
theorem commit (a : Aligned run h) (n : Nat) (ne : run.events n ≠ []) :
    Commit spec (run.queue n) (run.events n) (run.queue (n+1)) := by
  have init : Represents addr (run.memory 0) (run.queue 0) := by rw [a.empty]; exact a.idle
  exact (simulate (represents run init n) (run.step n)).2.resolve_left (fun x => ne x.1)

private theorem pairSteps {q r : List Id} {e f : Event Id}
    (nodup : q.Nodup) (act : Commit spec q [e,f] r) :
    Step (SerialGate.calls spec) (fun _ => False) (project q) e (middle spec (project q) e) ∧
    Step (SerialGate.calls spec) (fun _ => False) (middle spec (project q) e) f (project r) := by
  have path := commitRefines nodup act
  cases path with
  | cons first rest =>
    cases rest with
    | cons second last =>
      cases last
      cases act <;> cases first <;> first | contradiction | exact ⟨by constructor <;> assumption, second⟩

private theorem unchanged {n : Nat} (silent : run.events n = []) :
    run.queue (n+1) = run.queue n := by
  have act := run.step n
  generalize run.events n = es at act silent
  generalize run.memory n = s, run.memory (n+1) = t, run.queue n = q, run.queue (n+1) = r at act ⊢
  cases act with
  | silent => rfl
  | release => cases r <;> simp [releaseEvents] at silent
  | _ => simp at silent

private theorem nodup (a : Aligned run h) (n : Nat) : (run.queue n).Nodup := by
  induction n with
  | zero => simp [a.empty]
  | succ n ih =>
    by_cases empty : run.events n = []
    · rwa [unchanged empty]
    have c := commit a n empty
    generalize run.queue n = q, run.queue (n+1) = r, run.events n = es at c ih ⊢
    cases c <;> simp_all [List.nodup_cons] <;> grind

private theorem expand {q r : List Id} {e f : Event Id}
    (act : Commit spec q [e,f] r) :
    Boundary e ∧ view r f = middle spec (project q) e := by
  cases act <;> simp [Boundary, view, middle, project, initial, enqueue, leave, Eligible,
    Terminates, SerialGate.calls] <;> grind

private theorem raw (a : Aligned run h) (n : Nat) :
    Step (SerialGate.calls spec) (fun _ => False) (view (run.queue n) (h n))
      (h n) (view (run.queue (n+1)) (h (n+1))) := by
  cases a.tick n with
  | localStep n silent quiet next =>
    rw [boundary next, unchanged silent]
    cases e : h n <;> simp [e, Quiet] at quiet <;> exact .other _ _ trivial
  | single n events next =>
    have c := commit a n (by simp [events])
    rw [events] at c
    have before : Boundary (h n) := by
      generalize run.queue n = q, run.queue (n+1) = r, h n = e at c ⊢
      cases c <;> simp [Boundary]
    rw [boundary before, boundary next]
    cases commitRefines (nodup a n) c with
    | cons first rest => cases rest; exact first
  | pair n k tick events silent next =>
    have act := commit a n (by simp [events])
    rw [events] at act
    have both := pairSteps (nodup a n) act
    obtain ⟨before, gap⟩ := expand act
    rcases tick with rfl | rfl
    · rw [boundary before, gap]; exact both.1
    · rw [gap, boundary next, unchanged silent]; exact both.2

private theorem start (a : Aligned run h) : view (run.queue 0) (h 0) = initial := by
  rw [a.empty]
  have ok : Boundary (h 0) := by
    cases a.tick 0 with
    | localStep _ _ quiet => cases e : h 0 <;> simp_all [Quiet, Boundary]
    | single _ events =>
      have c := commit a 0 (by simp [events])
      rw [events] at c
      generalize run.queue 0 = q, run.queue (0+1) = r, h 0 = e at c ⊢
      cases c <;> simp [Boundary]
    | pair n _ k events =>
      have zero : n = 0 := by omega
      subst n
      have c := commit a 0 (by simp [events])
      rw [events] at c
      exact (expand c).1
  exact boundary ok []

/-- Per-drain projection at an observation boundary. A handoff saves an exit
and adds an enter obligation. Deferral may add more work before earlier
enters return. An inline exit with no successor uses a separate empty drain. -/
inductive Drain (h : History Id) (n : Nat) : List Id → List Id → Prop where
  | empty : Drain h n [] []
  | inline {i p} (release : Seen h (.release i p) n) (none : ∀ j, ¬ p j) :
      Drain h n [] [i]
  | defer {i j p pending exits} (prior : Drain h n pending exits)
      (release : Seen h (.release i p) n) (only : ∀ k, p k ↔ k = j) :
      Drain h n (j :: pending) (i :: exits)
  | batch {i p pending exits} (items : List Id) (prior : Drain h n pending exits)
      (release : Seen h (.release i p) n) (members : ∀ k, p k ↔ k ∈ items) :
      Drain h n (items ++ pending) (i :: exits)
  | returned {j pending exits} (prior : Drain h n (j :: pending) exits)
      (ret : Seen h (.returned j) n) : Drain h n pending exits
  | pop {i exits} (prior : Drain h n [] (i :: exits)) : Drain h n [] exits

/-- Every saved exit retains its release and all of its outstanding enter
obligations across deferrals. Popping is possible only after all returns. -/
theorem obligations {n : Nat} {pending exits : List Id} (d : Drain h n pending exits) :
    ∀ i ∈ exits, ∃ p, Seen h (.release i p) n ∧
      ∀ j, p j → j ∈ pending ∨ Seen h (.returned j) n := by
  induction d with
  | empty => simp
  | inline release none =>
    simp only [List.mem_singleton]
    rintro i rfl
    exact ⟨_, release, fun j chosen => (none j chosen).elim⟩
  | defer _ release only ih =>
    intro i mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact ⟨_, release, fun j chosen => .inl (List.mem_cons.mpr (.inl ((only j).mp chosen)))⟩
    obtain ⟨p, rel, prev⟩ := ih i old
    exact ⟨p, rel, fun j chosen => (prev j chosen).imp_left (List.mem_cons_of_mem _)⟩
  | batch items _ release members ih =>
    intro i mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact ⟨_, release, fun j chosen => .inl (List.mem_append.mpr (.inl ((members j).mp chosen)))⟩
    obtain ⟨p, rel, prev⟩ := ih i old
    exact ⟨p, rel, fun j chosen => (prev j chosen).imp_left (fun x => List.mem_append.mpr (.inr x))⟩
  | returned _ ret ih =>
    intro i mem
    obtain ⟨p, rel, prev⟩ := ih i mem
    refine ⟨p, rel, ?_⟩
    intro j chosen
    specialize prev j chosen
    simp only [List.mem_cons] at prev
    grind
  | pop _ ih => exact fun i mem => ih i (List.mem_cons_of_mem _ mem)

/-- Interface obligations for one-shot receiver nodes and client actions.
A delivered exit must come from the front of a drain with no pending enters. -/
structure Dispatch (h : History Id) : Prop where
  once : ∀ {n m}, Quiet (h n) → h n ≠ .idle → h n = h m → n = m
  enter : ∀ {i n}, h n = .enter i → Admitted h i n
  error : ∀ {i n}, h n = .error i → Seen h (.acquire i false) n
  returned : ∀ {i n}, h n = .returned i → Seen h (.enter i) n
  start : ∀ {i n}, h n = .startExit i → Seen h (.enter i) n
  release : ∀ {i p n}, h n = .release i p → Seen h (.startExit i) n
  exit : ∀ {i n}, h n = .exit i → ∃ rest, Drain h n [] (i :: rest)
  finish : ∀ {i n}, h n = .exitReturned i → Seen h (.exit i) n

private theorem unique (d : Dispatch h) {n : Nat} {e : Event Id}
    (eq : h n = e) (quiet : Quiet e) (live : e ≠ .idle) : ¬ Seen h e n := by
  rintro ⟨k, lt, prev⟩
  exact (Nat.ne_of_lt lt) (d.once (prev.symm ▸ quiet) (by rwa [prev]) (prev.trans eq.symm))

/-- The holder, waiters and unconsumed reservation computed from the queue
agree with the history at every tick, including the handoff gap. -/
theorem projection (a : Aligned run h) (n : Nat) :
    view (run.queue n) (h n) = snapshot h (promise h) n := by
  have inv : Valid (SerialGate.calls spec) (view (run.queue n) (h n)) ∧
      Matches h n (view (run.queue n) (h n)) := by
    induction n with
    | zero =>
      rw [start a]
      refine ⟨validInitial, ?_⟩
      constructor <;> simp [initial, Holding, Waiting, Admitted, Success, Released, Seen]
    | succ k ih =>
      exact ⟨preserve ih.1 (raw a k), advance ih.2 ih.1
        (fun _ eq => a.fresh eq true) rfl (raw a k)⟩
  have owed : ∀ i, (view (run.queue n) (h n)).owed i ↔ promise h n i := by
    intro i
    unfold promise
    cases h n <;> cases run.queue n <;> simp [view, project, initial, eq_comm]
  have ext {s t : State Id} (held : ∀ i, s.held i ↔ t.held i)
      (wait : ∀ i, s.waiting i ↔ t.waiting i) (due : ∀ i, s.owed i ↔ t.owed i) : s = t := by
    cases s; cases t
    congr 1 <;> funext i <;> apply propext
    · exact held i
    · exact wait i
    · exact due i
  exact ext inv.2.held inv.2.waiting owed

private theorem init (a : Aligned run h) : snapshot h (promise h) 0 = initial :=
  (projection a 0).symm.trans (start a)

/-- Expanding CAS decisions and inserting callback ticks preserves the
serial gate reservation policy at every observation. -/
theorem step (a : Aligned run h) (n : Nat) :
    Step (SerialGate.calls spec) (fun _ => False) (snapshot h (promise h) n)
      (h n) (snapshot h (promise h) (n+1)) := by
  rw [← projection a n, ← projection a (n+1)]
  exact raw a n

private theorem valid (a : Aligned run h) (n : Nat) :
    Valid (SerialGate.calls spec) (snapshot h (promise h) n) := by
  induction n with
  | zero => rw [init a]; exact validInitial
  | succ k ih => exact preserve ih (step a k)

private theorem selectedNext (a : Aligned run h) {n i p} (rel : h n = .release i p) :
    Holding h i n ∧ ∀ j, p j → Waiting h j n ∧ h (n+1) = .admit j := by
  have act := step a n
  rw [rel] at act
  generalize eq : snapshot h (promise h) (n+1) = t at act
  cases act with
  | other => contradiction
  | release _ _ held choice =>
    refine ⟨held, fun j chosen => ⟨(choice.queued j chosen).1, ?_⟩⟩
    change (snapshot h (promise h) (n+1)).owed j
    rw [eq]
    exact .inr chosen

/-- Aligned queue decisions and one-shot dispatch satisfy the complete
serial protocol, including the return barrier on a predecessor's exit. -/
theorem history (a : Aligned run h) (d : Dispatch h) :
    SerialGate.HistoryOf spec h (promise h) where
  empty := init a
  step := step a
  fresh := a.fresh
  admit := fun {_ n} adm => (valid a n).subset _ adm
  enter := fun e => ⟨d.enter e, unique d e trivial (by simp)⟩
  error := fun e => ⟨d.error e, unique d e trivial (by simp)⟩
  returned := fun e => ⟨d.returned e, unique d e trivial (by simp)⟩
  startExit := fun e => ⟨d.start e, unique d e trivial (by simp)⟩
  exitReturned := fun e => ⟨d.finish e, unique d e trivial (by simp)⟩
  release := fun e => ⟨(selectedNext a e).1, d.release e, fun j p => ((selectedNext a e).2 j p).1⟩
  batchReady := by
    intro i p n m j rel pj enter k pk
    have same := (selectedNext a rel).2
    have eq := ((same j pj).2.symm.trans (same k pk).2)
    cases eq
    exact d.enter enter
  handoff := by
    intro i p n m j rel lt pj pending
    have next := ((selectedNext a rel).2 j pj).2
    have eq : m = n+1 := by
      apply Classical.byContradiction
      intro later
      exact pending ⟨n+1, by omega, next⟩
    subst m
    simp [next, pj]
  exit := by
    intro i n e
    obtain ⟨rest, drain⟩ := d.exit e
    obtain ⟨p, rel, all⟩ := obligations drain i (by simp)
    exact ⟨unique d e trivial (by simp), p, rel, by simpa using all⟩

end Gates.TaskQueueHistory
