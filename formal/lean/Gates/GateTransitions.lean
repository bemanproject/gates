-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import Gates.Deadlock

/-!
# Reservation transitions common to the two paper models

The protocol supplies callback order, freshness and handoff guards. This layer
decides which acquisitions succeed, which admissions are owed, and which
waiters a release may select. A promise consumes capacity before admission.
-/

namespace Gates.GateTransitions

open GateProtocol

variable {Id : Type}

/-- Requests have immutable access modes and acquisition kinds across all steps. -/
structure Calls (Id : Type) where
  /-- Shared access. Always false for a serial gate. -/
  reader : Id → Prop
  /-- A speculative request must succeed immediately or fail. -/
  speculative : Id → Prop

/-- Only admission and release change the holders. A promise is still a waiter. -/
structure State (Id : Type) where
  /-- Admitted, unreleased requests. -/
  held : Id → Prop
  /-- All successful requests awaiting admission. -/
  waiting : Id → Prop
  /-- Immediate acquisitions and selected successors awaiting admission. -/
  owed : Id → Prop

/-- Construction has no outstanding work. -/
def initial : State Id := ⟨fun _ => False, fun _ => False, fun _ => False⟩

/-- Capacity committed to a holder or to a promised admission. -/
def Reserved (s : State Id) (i : Id) := s.held i ∨ s.owed i

/-- Destruction observes the state without advancing it. -/
def Terminates (s : State Id) := ∃ i, s.held i ∨ s.waiting i

/-- Distinct users can coexist only if both are readers. -/
def Compatible (reader users : Id → Prop) :=
  ∀ i j, users i → users j → i = j ∨ (reader i ∧ reader j)

/-- An empty gate admits either mode. A policy may let readers join other readers.
The decision uses the acquisition snapshot and does not depend on speculation. -/
def Eligible (c : Calls Id) (join : State Id → Prop) (s : State Id) (i : Id) :=
  ¬ Terminates s ∨ (c.reader i ∧ join s ∧ ∀ j, Reserved s j → c.reader j)

/-- Record a successful acquisition, reserving its place iff eligible at that instant. -/
def enqueue (s : State Id) (i : Id) (now : Prop) : State Id :=
  ⟨s.held, fun j => s.waiting j ∨ j = i, fun j => s.owed j ∨ (j = i ∧ now)⟩

/-- Admission converts one promise into a holder without testing the holder count. -/
def grant (s : State Id) (i : Id) : State Id :=
  ⟨fun j => s.held j ∨ j = i, fun j => s.waiting j ∧ j ≠ i, fun j => s.owed j ∧ j ≠ i⟩

/-- A release replaces the outgoing holder by promises for the selected batch. -/
def leave (s : State Id) (i : Id) (p : Id → Prop) : State Id :=
  ⟨fun j => s.held j ∧ j ≠ i, s.waiting, fun j => s.owed j ∨ p j⟩

/-- Selection policy contract. The last condition is the inferred no-stall rule for P4367. -/
structure Selection (c : Calls Id) (s : State Id) (i : Id) (p : Id → Prop) : Prop where
  -- Select only unpromised waiters.
  queued : ∀ j, p j → s.waiting j ∧ ¬ s.owed j
  -- New promises must fit alongside remaining commitments.
  fits : Compatible c.reader (Reserved (leave s i p))
  -- If no commitment remains, a nonempty queue requires a nonempty choice.
  serve : (∀ j, ¬ (s.held j ∧ j ≠ i) ∧ ¬ s.owed j) →
    (∃ j, s.waiting j) → ∃ j, p j

/-- One reservation action. Other protocol events leave this projection unchanged. -/
inductive Step (c : Calls Id) (join : State Id → Prop) :
    State Id → Event Id → State Id → Prop
  /-- Ordinary requests always queue successfully. A successful try is eligible. -/
  | acquire (s i) (ok : c.speculative i → Eligible c join s i) :
      Step c join s (.acquire i true) (enqueue s i (Eligible c join s i))
  /-- An unavailable try records its failure without changing any reservation. -/
  | busy (s i) (spec : c.speculative i) (no : ¬ Eligible c join s i) :
      Step c join s (.acquire i false) s
  /-- Only an existing promise authorizes admission. -/
  | admit (s i) (owed : s.owed i) : Step c join s (.admit i) (grant s i)
  /-- Successor choice is nondeterministic within the policy contract. -/
  | release (s i p) (held : s.held i) (choice : Selection c s i p) :
      Step c join s (.release i p) (leave s i p)
  /-- Neither callbacks nor client actions modify reservations. -/
  | other (s e) (quiet : match e with
      | .acquire .. | .admit .. | .release .. => False
      | _ => True) : Step c join s e s

/-- Both the compatibility bound and the existence of an owner or a promise are inductive. -/
structure Valid (c : Calls Id) (s : State Id) : Prop where
  -- Every promise belongs to a waiter.
  subset : ∀ i, s.owed i → s.waiting i
  -- No capacity conflict, even across a delayed admission.
  fits : Compatible c.reader (Reserved s)
  -- A busy gate always has someone who can make progress.
  live : Terminates s → ∃ i, Reserved s i

variable {c : Calls Id} {join : State Id → Prop} {s t : State Id} {e : Event Id}

/-- Empty construction satisfies all reservation invariants. -/
theorem validInitial : Valid c initial := by
  constructor <;> simp [initial, Compatible, Reserved, Terminates]

/-- Every permitted policy preserves capacity and the existence of a progress candidate. -/
theorem preserve (v : Valid c s) (step : Step c join s e t) : Valid c t := by
  obtain ⟨sub, fits, live⟩ := v
  cases step with
  | acquire i ok =>
    by_cases now : Eligible c join s i
    · have readers : ∀ j, Reserved s j → c.reader i ∧ c.reader j := by
        intro j hj
        rcases now with empty | ⟨r, _, all⟩
        · exact False.elim (empty ⟨j, hj.imp_right (sub j)⟩)
        · exact ⟨r, all j hj⟩
      constructor
      · simp [enqueue, now]; grind
      · unfold Compatible at *
        simp only [Reserved, enqueue, now] at *
        grind
      · exact fun _ => ⟨i, .inr (.inr ⟨rfl, now⟩)⟩
    · have busy : Terminates s := Classical.byContradiction fun empty => now (.inl empty)
      constructor
      · simp [enqueue, now]; grind
      · simpa [Compatible, enqueue, Reserved, now] using fits
      · intro _; simpa [enqueue, Reserved, now] using live busy
  | admit i owed =>
    constructor
    · simp [grant]; grind
    · unfold Compatible at *
      simp only [Reserved, grant] at *
      grind
    · exact fun _ => ⟨i, .inl (.inr rfl)⟩
  | release i p held choice =>
    refine ⟨?_, choice.fits, ?_⟩
    · exact fun j hj => hj.elim (sub j) (fun h => (choice.queued j h).1)
    · rintro ⟨j, hj⟩
      apply Classical.byContradiction
      intro none
      have empty : ∀ k, ¬ (s.held k ∧ k ≠ i) ∧ ¬ s.owed k :=
        fun k => ⟨fun h => none ⟨k, .inl h⟩, fun h => none ⟨k, .inr (.inl h)⟩⟩
      obtain ⟨u, hu⟩ := choice.serve empty ⟨j, hj.resolve_left (empty j).1⟩
      exact none ⟨u, .inr (.inr hu)⟩
  | other | busy => exact ⟨sub, fits, live⟩

/-- Read the reservation state at a common protocol prefix. -/
def snapshot (h : History Id) (promises : Nat → Id → Prop) (n : Nat) : State Id :=
  ⟨fun i => Holding h i n, fun i => Waiting h i n, promises n⟩

/-- The gate refines the common protocol by restricting each event and recording promises.
Freshness, batch order and callback sequencing are inherited protocol guards. -/
structure Run (c : Calls Id) (join : State Id → Prop) (h : History Id)
    (promises : Nat → Id → Prop) : Prop extends Legal h where
  -- Construction has no promises.
  empty : snapshot h promises 0 = initial
  -- Every observed step must obey the gate policy.
  step : ∀ n, Step c join (snapshot h promises n) (h n) (snapshot h promises (n+1))

variable {h : History Id} {b : Nat → Id → Prop}

/-- At every reachable prefix, including between release and admission, reservations are valid. -/
theorem invariant (run : Run c join h b) (n : Nat) : Valid c (snapshot h b n) := by
  induction n with
  | zero => rw [run.empty]; exact validInitial
  | succ n ih => exact preserve ih (run.step n)

/-- Destruction calls terminate exactly when some successful request has yet to release. -/
theorem destruction (run : Run c join h b) (n : Nat) :
    Terminates (snapshot h b n) ↔ ∃ i, Outstanding h i n := by
  simp only [Terminates, snapshot, (conservation run.toLegal _ n).1, or_comm]

/-- The gate's selection and delivery obligations are independent of waiter fairness.
A promise is serviced by executing its admission step, even if further requests arrive. -/
structure Service (h : History Id) (b : Nat → Id → Prop) : Prop where
  -- Promises include all members of every selected batch.
  grant : ∀ i n, b n i → ∃ k ≥ n, h k = .admit i
  -- An enabled enter receiver eventually runs.
  enter : ∀ i n, Admitted h i n → ∃ m ≥ n, Seen h (.enter i) m
  -- Work terminates and the client eventually starts exit.
  client : ∀ i n, Seen h (.enter i) n → ∃ m ≥ n, Seen h (.startExit i) m
  -- Every started exit eventually executes its release.
  release : ∀ i n, Seen h (.startExit i) n → ∃ m ≥ n, Released h i m

/-- A busy gate without holders has a promised admission. Its service yields the first
progress premise of the general protocol, without requiring fair selection among waiters. -/
theorem service (run : Run c join h b) (fair : Service h b) : Progress.Service h := by
  refine ⟨?_, fair.enter, fair.client, fair.release⟩
  intro n busy none
  have work : ∃ i, Outstanding h i n :=
    Classical.byContradiction fun no => busy (fun i out => no ⟨i, out⟩)
  obtain ⟨i, reserved⟩ := (invariant run n).live ((destruction run n).mpr work)
  obtain ⟨k, nk, grant⟩ := fair.grant i n (reserved.resolve_left (none i))
  refine ⟨k+1, by omega, i, ⟨k, by omega, grant⟩, ?_⟩
  rintro ⟨p, m, lt, r⟩
  by_cases eq : m = k
  · subst m; simp [grant] at r
  · exact (run.admit grant).2 (seenMono (run.release r).1.1 (by omega))

/-- Finite successful submissions drain for either gate. Exit delivery additionally
requires the releasing callbacks to run, including returns of selected enter receivers. -/
theorem completes (run : Run c join h b) (fair : Service h b)
    (delivery : Progress.ExitDelivery h) {ids : List Id} {cut : Nat}
    (closed : Progress.Closed h ids cut) {i n} (a : Success h i n) :
    ∃ m ≥ n, Admitted h i m ∧ Released h i m ∧ Seen h (.exit i) m :=
  Progress.individual run.toLegal (service run fair) delivery closed a

/-- A failed acquisition is speculative and leaves the entire reservation state unchanged. -/
theorem failedTry {i : Id} (step : Step c join s (.acquire i false) t) :
    c.speculative i ∧ ¬ Eligible c join s i ∧ t = s := by
  cases step with
  | busy _ spec no => exact ⟨spec, no, rfl⟩
  | other _ quiet => contradiction

/-- For either mode, eligibility at acquisition decides success and a successful
immediate request remains promised in the next state. -/
theorem decision {i : Id} {ok : Bool} (step : Step c join s (.acquire i ok) t) :
    (ok = true ↔ (c.speculative i → Eligible c join s i)) ∧
    (Eligible c join s i → t.owed i) := by
  cases step with
  | acquire _ good => exact ⟨iff_of_true rfl good, fun now => .inr ⟨rfl, now⟩⟩
  | busy _ spec no => simp [spec, no]
  | other _ quiet => contradiction

/-- Protected work inherits compatibility when each job stays within its reservation. -/
theorem protectedJobs (run : Run c join h b) (n : Nat) (work : Id → Prop)
    (inside : ∀ i, work i → Holding h i n) : Compatible c.reader work :=
  fun i j a d => (invariant run n).fits i j (.inl (inside i a)) (.inl (inside j d))

/-- Every promise made by a release is serviced, including the last member
of a reader batch. Other requests may arrive before these admissions. -/
theorem batchDelivery (run : Run c join h b) (fair : Service h b)
    {i j : Id} {p : Id → Prop} {n : Nat}
    (release : h n = .release i p) (selected : p j) :
    ∃ m > n, Seen h (.enter j) m := by
  have batch {x y : State Id} (act : Step c join x (.release i p) y) : y.owed j := by
    cases act with
    | release => exact .inr selected
    | other _ quiet => contradiction
  have step := run.step n
  rw [release] at step
  obtain ⟨k, nk, grant⟩ := fair.grant j (n+1) (batch step)
  obtain ⟨m, km, enter⟩ := fair.enter j (k+1) ⟨k, by omega, grant⟩
  exact ⟨m, by omega, enter⟩

/-- Finite submissions and service give the enter-delivery premise of each handoff.
If enter callbacks return and ready exits are dispatched, all exit completions are delivered. -/
theorem exitDelivery (run : Run c join h b) (fair : Service h b)
    {ids : List Id} {cut : Nat} (closed : Progress.Closed h ids cut)
    (returns : ∀ j n, Seen h (.enter j) n → ∃ m ≥ n, Seen h (.returned j) m)
    (dispatch : ∀ i p n, Seen h (.release i p) n → (∀ j, p j → Seen h (.returned j) n) →
      ∃ m ≥ n, Seen h (.exit i) m) : Progress.ExitDelivery h := by
  rintro i n ⟨p, k, kn, release⟩
  have finite : ∀ j, p j → j ∈ ids := by
    intro j chosen
    have acquired := ((run.release release).2.2 j chosen).1
    exact (closed.fixed (max cut k) (Nat.le_max_left _ _) j).mp
      (seenMono acquired (Nat.le_max_right _ _))
  have returned : ∀ j, p j → ∃ m, Seen h (.returned j) m := by
    intro j chosen
    obtain ⟨u, _, enter⟩ := batchDelivery run fair release chosen
    obtain ⟨v, _, ret⟩ := returns j u enter
    exact ⟨v, ret⟩
  obtain ⟨m, nm, all⟩ := Deadlock.batchReturns n ids finite returned
  obtain ⟨u, mu, delivered⟩ := dispatch i p m ⟨k, by omega, release⟩ all
  exact ⟨u, by omega, delivered⟩

/-- A common protocol prefix counts each admission and release once at most,
even though reservation states record membership rather than counts. -/
theorem uniqueEvents (run : Run c join h b) (i : Id) (n m : Nat) (lt : n < m) :
    (h n = .admit i → h m ≠ .admit i) ∧
    (∀ p q, h n = .release i p → h m ≠ .release i q) :=
  ⟨fun a d => (run.admit d).2 ⟨n, lt, a⟩,
   fun p _ a d => (run.release d).1.2 ⟨p, n, lt, a⟩⟩


/-- Registering a contended ordinary request can leave every existing holder in place.
This is a reservation transition. It does not say when the caller's start returns. -/
theorem register (c : Calls Id) (join : State Id → Prop) (s : State Id) (i : Id)
    (ordinary : ¬ c.speculative i) (busy : ¬ Eligible c join s i)
    (fresh : ¬ s.waiting i) (valid : Valid c s) :
    ∃ t, Step c join s (.acquire i true) t ∧ t.held = s.held ∧ t.waiting i ∧ ¬ t.owed i := by
  refine ⟨_, .acquire s i (fun spec => False.elim (ordinary spec)), rfl, .inr rfl, ?_⟩
  exact fun promised => promised.elim (fun old => fresh (valid.subset i old)) (fun new => busy new.2)

/-- The caller's local control state, independent of receiver invocation and return. -/
inductive StartPhase where
  /-- The caller is about to register its request. -/
  | starting
  /-- Registration succeeded and the request must queue. -/
  | queued
  /-- The caller has returned from start. -/
  | returned

/-- Local steps for an ordinary contended start. The design rule is that returning
after registration is unconditional. No release, admission or callback step is required. -/
inductive StartStep (c : Calls Id) (join : State Id → Prop) (i : Id) :
    State Id × StartPhase → State Id × StartPhase → Prop
  /-- Use the paper's acquisition transition and record the queued outcome. -/
  | queue {s t : State Id} (act : Step c join s (.acquire i true) t) (queued : ¬ t.owed i) :
      StartStep c join i (s, .starting) (t, .queued)
  /-- Return to the caller without touching the gate. -/
  | finish (s : State Id) : StartStep c join i (s, .queued) (s, .returned)

/-- For either gate, a fresh ordinary request that cannot enter immediately has a
registration and return path retaining the entire original holder set. -/
theorem canRegister (c : Calls Id) (join : State Id → Prop) (i : Id)
    (ordinary : ¬ c.speculative i) (holders : Id → Prop) :
    Dependencies.CanRegister (StartStep c join i)
      (fun x => x.2 = .starting ∧ x.1.held = holders ∧ Valid c x.1 ∧
        ¬ x.1.waiting i ∧ ¬ Eligible c join x.1 i)
      (fun x => x.1.held = holders)
      (fun x => x.2 = .returned ∧ x.1.waiting i ∧ ¬ x.1.owed i) := by
  rintro ⟨s, phase⟩ ⟨ph, retained, valid, fresh, busy⟩
  change phase = .starting at ph
  subst phase
  obtain ⟨t, act, same, waiting, queued⟩ := register c join s i ordinary busy fresh valid
  have keep := same.trans retained
  exact ⟨(t, .returned), .next (.next (.startHere retained) (.queue act queued) keep)
    (.finish t) keep, rfl, waiting, queued⟩

/-- Every fair local execution returns. Scheduling may delay either step, but cannot
postpone an enabled step forever. No progress by an existing holder is assumed. -/
theorem startReturns (c : Calls Id) (join : State Id → Prop) (i : Id)
    (ordinary : ¬ c.speculative i) (valid : Valid c s) (fresh : ¬ s.waiting i)
    (busy : ¬ Eligible c join s i) (trace : Nat → State Id × StartPhase)
    (start : trace 0 = (s, .starting))
    (fair : ∀ n, (∃ y, StartStep c join i (trace n) y) →
      ∃ m > n, StartStep c join i (trace n) (trace m)) :
    ∃ m, (trace m).2 = .returned ∧ (trace m).1.held = s.held ∧ (trace m).1.waiting i := by
  obtain ⟨t, act, _, _, queued⟩ := register c join s i ordinary busy fresh valid
  obtain ⟨n, _, first⟩ := fair 0 (by rw [start]; exact ⟨_, .queue act queued⟩)
  rw [start] at first
  generalize eq : trace n = next at first
  cases first with
  | @queue u v action _ =>
    obtain ⟨m, _, last⟩ := fair n (by rw [eq]; exact ⟨_, .finish _⟩)
    rw [eq] at last
    refine ⟨m, ?_⟩
    generalize trace m = result at *
    cases last
    cases action with
    | acquire => exact ⟨rfl, rfl, .inr rfl⟩
    | other _ quiet => contradiction

private theorem seenNext (n : Nat) (e : Event Id) :
    Seen h e (n+1) ↔ Seen h e n ∨ h n = e := by
  constructor
  · rintro ⟨k, lt, eq⟩
    by_cases same : k = n
    · exact .inr (same ▸ eq)
    · exact .inl ⟨k, by omega, eq⟩
  · rintro (prev | eq)
    · exact seenMono prev (by omega)
    · exact ⟨n, by omega, eq⟩

private theorem releasedNext (n : Nat) (i : Id) :
    Released h i (n+1) ↔ Released h i n ∨ ∃ p, h n = .release i p := by
  simp only [Released, seenNext, exists_or]

/-- Agreement between reservation state and the observed history. -/
structure Matches (h : History Id) (n : Nat) (s : State Id) : Prop where
  held : ∀ i, s.held i ↔ Holding h i n
  waiting : ∀ i, s.waiting i ↔ Waiting h i n
  admitted : ∀ i, Admitted h i n → Success h i n
  released : ∀ i, Released h i n → Admitted h i n

/-- A reservation step preserves agreement for either gate policy. -/
theorem advance {c : Calls Id} {join : State Id → Prop} {n : Nat} {s t : State Id} {e : Event Id}
    (prev : Matches h n s) (v : Valid c s)
    (fresh : ∀ i, e = .acquire i true → ¬ Success h i n) (eq : h n = e)
    (act : Step c join s e t) :
    Matches h (n+1) t := by
  have move (i : Id) := prev.held i
  have wait (i : Id) := prev.waiting i
  have past := prev.admitted
  have earlier := prev.released
  unfold Holding Waiting Admitted Success at *
  cases act with
  | other e quiet =>
    have acq : ∀ i, h n ≠ .acquire i true := by cases e <;> simp_all
    have adm : ∀ i, h n ≠ .admit i := by cases e <;> simp_all
    have rel : ∀ i p, h n ≠ .release i p := by cases e <;> simp_all
    constructor <;> simp [Holding, Waiting, Admitted, Success, releasedNext, seenNext, acq, adm, rel]
      <;> assumption
  | admit i owed =>
    have pending := (wait i).mp (v.subset i owed)
    constructor <;> simp [grant, Holding, Waiting, Admitted, Success, releasedNext, seenNext, eq] <;> grind
  | _ =>
    constructor <;> simp [leave, enqueue, Holding, Waiting, Admitted, Success, releasedNext,
      seenNext, eq] <;> grind

end Gates.GateTransitions
