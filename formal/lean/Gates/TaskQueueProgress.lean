-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import Gates.AtomicTaskQueue

/-!
# Retry and drain progress

Time counts queue decisions, including silent steps. Separate the scheduling
and weak CAS assumptions from consequences of the queue algorithm.
-/

namespace Gates.TaskQueueProgress

open GateProtocol AtomicTaskQueue

variable {Id Addr : Type} [DecidableEq Addr] {addr : Id → Addr} {spec : Id → Prop}

/-- An infinite schedule of atomic decisions. Idle time may stutter. -/
structure Schedule (addr : Id → Addr) (spec : Id → Prop) where
  memory : Nat → Memory Addr
  queue : Nat → List Id
  events : Nat → List (Event Id)
  step : ∀ n, Decision addr spec (memory n) (queue n) (events n) (memory (n+1)) (queue (n+1))

variable (run : Schedule addr spec)

/-- Successful acquisitions and releases are the only updates to the pointer. -/
def Update (n : Nat) :=
  (∃ i, Event.acquire i true ∈ run.events n) ∨ (∃ i p, Event.release i p ∈ run.events n)

private theorem unchanged {s t : Memory Addr} {q r : List Id} {es : List (Event Id)}
    (act : Decision addr spec s q es t r)
    (quiet : ¬ ((∃ i, Event.acquire i true ∈ es) ∨ ∃ i p, Event.release i p ∈ es)) :
    t = s := by
  cases act with
  | release => cases r <;> simp [releaseEvents] at quiet
  | _ => simp_all

/-- A mismatched comparison witnesses a successful acquisition or release
between the load and the attempt, even if several addresses were recycled. -/
theorem interference {load cas : Nat} (order : load ≤ cas)
    (miss : (run.memory load).top ≠ (run.memory cas).top) :
    ∃ k, load ≤ k ∧ k < cas ∧ Update run k := by
  induction order with
  | refl => exact (miss rfl).elim
  | @step k le ih =>
    by_cases changed : Update run k
    · exact ⟨k, le, Nat.lt_succ_self _, changed⟩
    rw [unchanged (run.step k) changed] at miss
    obtain ⟨m, hm, lt, act⟩ := ih miss
    exact ⟨m, hm, by omega, act⟩

/-- A pending operation keeps getting scheduled. After any cutoff it has
either finished or eventually makes a nonspurious attempt with a refreshed
observation. A match commits. This allows unbounded interference. -/
def FairAttempts (start : Nat) (done : Nat → Prop) :=
  ∀ cut ≥ start, (∃ k, start ≤ k ∧ k < cut ∧ done k) ∨
    ∃ load cas, cut ≤ load ∧ load ≤ cas ∧
      ((run.memory load).top = (run.memory cas).top → done cas)

/-- After the last interfering update a fairly retried operation commits.
Once it commits, further updates are unrestricted. -/
theorem retryProgress {start cut : Nat} {done : Nat → Prop}
    (fair : FairAttempts run start done)
    (finite : ∀ k ≥ cut, start ≤ k → Update run k → ∃ m, start ≤ m ∧ m ≤ k ∧ done m) : ∃ k ≥ start, done k := by
  rcases fair (max start cut) (by omega) with ⟨k, le, _, ok⟩ | ⟨load, cas, hl, hc, commit⟩
  · exact ⟨k, le, ok⟩
  by_cases eq : (run.memory load).top = (run.memory cas).top
  · exact ⟨cas, by omega, commit eq⟩
  obtain ⟨k, le, _, act⟩ := interference run hc eq
  obtain ⟨m, hm, _, ok⟩ := finite k (by omega) (by omega) act
  exact ⟨m, hm, ok⟩

/-- Once submissions have settled, failed tries may continue indefinitely. -/
def Closed (cut : Nat) := ∀ n ≥ cut, ∀ i, Event.acquire i true ∉ run.events n

/-- Some holder releases in this step. -/
def Release (n : Nat) := ∃ i p, Event.release i p ∈ run.events n

private theorem lengthStep {s t : Memory Addr} {q r : List Id} {es : List (Event Id)}
    (act : Decision addr spec s q es t r) (closed : ∀ i, Event.acquire i true ∉ es) :
    r.length ≤ q.length ∧ ((∃ i p, Event.release i p ∈ es) → r.length < q.length) := by
  cases act with
  | release => simp
  | _ => simp_all

private theorem nonincreasing {cut n m : Nat} (closed : Closed run cut)
    (le : cut ≤ n) (later : n ≤ m) : (run.queue m).length ≤ (run.queue n).length := by
  induction later with
  | refl => exact Nat.le_refl _
  | @step k hk ih =>
    exact Nat.le_trans (lengthStep (run.step k) (closed k (Nat.le_trans le hk))).1 ih

/-- Once successful arrivals stop, the queue eventually stays empty if
each holder starts exit and its release CAS gets fair attempts. No fairness
of waiter selection or delivery of final exit callbacks is used. -/
theorem drains {cut : Nat} (closed : Closed run cut)
    (service : ∀ n ≥ cut, run.queue n ≠ [] → FairAttempts run n (Release run)) :
    ∃ n ≥ cut, ∀ m ≥ n, run.queue m = [] := by
  obtain ⟨n, le, empty⟩ := Progress.reachesGoal Nat.lt_wfRel.wf
    (fun n => (run.queue n).length) (fun n => run.queue n = []) cut (by
      intro n le busy
      obtain ⟨k, later, release⟩ := retryProgress run (cut := cut) (service n le busy) (by
        rintro k hk nk (⟨i, success⟩ | released)
        · exact (closed k hk i success).elim
        · exact ⟨k, nk, Nat.le_refl _, released⟩)
      have drop := (lengthStep (run.step k) (closed k (by omega))).2 release
      exact ⟨k+1, by omega, Nat.lt_of_lt_of_le drop (nonincreasing run closed le later)⟩)
  refine ⟨n, le, ?_⟩
  intro m later
  have bound := nonincreasing run closed le later
  simpa [empty] using bound

/-- Starting from a valid chain, each atomic decision preserves the link
between the physical pointer and the logical queue. -/
theorem represents (initial : Represents addr (run.memory 0) (run.queue 0)) (n : Nat) :
    Represents addr (run.memory n) (run.queue n) := by
  induction n with
  | zero => exact initial
  | succ k ih => exact (simulate ih (run.step k)).1

/-- After drain the physical pointer stays at the idle marker, even if
unsuccessful comparisons or local steps continue. -/
theorem eventuallyIdle {cut : Nat} (initial : Represents addr (run.memory 0) (run.queue 0))
    (closed : Closed run cut)
    (service : ∀ n ≥ cut, run.queue n ≠ [] → FairAttempts run n (Release run)) :
    ∃ n ≥ cut, ∀ m ≥ n, (run.memory m).top = .idle := by
  obtain ⟨n, le, empty⟩ := drains run closed service
  refine ⟨n, le, ?_⟩
  intro m later
  have rep := represents run initial m
  rw [empty m later] at rep
  exact rep

end Gates.TaskQueueProgress
