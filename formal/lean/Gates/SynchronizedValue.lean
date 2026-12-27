-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import Gates.Deadlock

/-!
# Contention on synchronized_value

One bounded queue update per caller. Lists encode sets of runnable,
sleeping and notifying threads. A failed test followed by wait(true) may
sleep only while the flag is set. A changed flag permits a retry. The
model combines rechecking the flag with the next attempt and treats idle
time as stuttering. Clear and notify are separate.
-/

namespace Gates.SynchronizedValue

open Dependencies

variable {T : Type}

/-- Each thread has one outstanding operation in the finite contention window.
The owner is a singleton list or empty. Completed callbacks leave the window. -/
structure Lock (T : Type) where
  test : List T
  owner : List T
  sleep : List T
  notify : List T
  callbacks : List T

/-- All unfinished callers. -/
def live (s : Lock T) := s.test ++ s.owner ++ s.sleep ++ s.notify ++ s.callbacks

/-- Threads capable of advancing a sleeper without running user code. -/
def routes (s : Lock T) := s.test ++ s.owner ++ s.notify

/-- One step. The owner performs a bounded update before clearing the flag.
A new test can acquire between clear and notification. -/
inductive Move : Lock T → Lock T → Prop where
  | take (i ts ss ns cs) : Move ⟨i::ts, [], ss, ns, cs⟩ ⟨ts, [i], ss, ns, cs⟩
  | wait (i ts j ss ns cs) : Move ⟨i::ts, [j], ss, ns, cs⟩ ⟨ts, [j], i::ss, ns, cs⟩
  | clear (i ts ss ns cs) : Move ⟨ts, [i], ss, ns, cs⟩ ⟨ts, [], ss, i::ns, cs⟩
  | wake (i j ts os ss ns cs) :
      Move ⟨ts, os, j::ss, i::ns, cs⟩ ⟨j::ts, os, ss, ns, i::cs⟩
  | notify (i ts os ns cs) : Move ⟨ts, os, [], i::ns, cs⟩ ⟨ts, os, [], ns, i::cs⟩
  | finish (i ts os ss ns cs) : Move ⟨ts, os, ss, ns, i::cs⟩ ⟨ts, os, ss, ns, cs⟩

/-- Order in each group is arbitrary. No FIFO guarantee is needed. -/
def Reorder (s t : Lock T) :=
  s.test.Perm t.test ∧ s.owner = t.owner ∧ s.sleep.Perm t.sleep ∧
  s.notify.Perm t.notify ∧ s.callbacks.Perm t.callbacks

/-- An operation can choose any enabled thread or sleeper. -/
def Step (s t : Lock T) := ∃ u, Reorder s u ∧ Move u t

/-- No duplicates, at most one owner and a notification path for every sleeper. -/
def Valid (s : Lock T) :=
  (live s).Nodup ∧ s.owner.length ≤ 1 ∧ (s.sleep ≠ [] → routes s ≠ [])

variable {s t : Lock T}

/-- Distinct callers begin outside the critical section. -/
theorem initial {ts : List T} (ids : ts.Nodup) : Valid ⟨ts, [], [], [], []⟩ := by
  simp [Valid, live, ids]

private theorem reorder (v : Valid s) (p : Reorder s t) : Valid t := by
  obtain ⟨a,b,c,d,e⟩ := p
  have perm : (live s).Perm (live t) :=
    (((a.append (List.Perm.of_eq b)).append c).append d).append e
  refine ⟨perm.nodup_iff.mp v.1, b ▸ v.2.1, ?_⟩
  have old := v.2.2
  have lens := a.length_eq
  have lens' := c.length_eq
  have lens'' := d.length_eq
  simp only [routes, ne_eq, ← List.length_eq_zero_iff, List.length_append] at old ⊢
  rwa [← lens, ← lens', ← lens'', ← b]

/-- Every interleaving preserves exclusive ownership and a path to wakeup. -/
theorem preserve (v : Valid s) (act : Step s t) : Valid t := by
  obtain ⟨u,p,m⟩ := act
  have inv := reorder v p
  clear v p
  cases m <;> simp_all [Valid, routes, live, List.nodup_append, List.nodup_cons] <;> grind

/-- Clear requires no condition on sleepers, reservations or callbacks. -/
theorem ownerCanRelease (i : T) (ts ss ns cs : List T) :
    Move ⟨ts, [i], ss, ns, cs⟩ ⟨ts, [], ss, i::ns, cs⟩ := .clear ..

/-- No thread executes a user callback while holding this lock. -/
theorem outside (v : Valid s) (i : T) (cb : i ∈ s.callbacks) : i ∉ s.owner := by
  have nodup := v.1
  simp [live, List.nodup_append] at nodup
  grind

/-- Internal waits have a route through an owner, a notifier or a runnable
contender. A route may involve all such threads. -/
def waits (s : Lock T) : Waits T Unit :=
  ⟨fun i _ => i ∈ s.sleep, fun _ r => r = (· ∈ routes s) ∧ routes s ≠ []⟩

/-- A nonempty closed group of threads waiting only on the flag is impossible. -/
theorem deadlockFree (v : Valid s) : ¬ CppDeadlock (waits s) := by
  classical
  apply ranked _ (fun i => if i ∈ s.sleep then 1 else 0)
  intro i _ blocked
  change i ∈ s.sleep at blocked
  refine ⟨(· ∈ routes s), ⟨rfl, v.2.2 (by intro eq; simp [eq] at blocked)⟩, ?_⟩
  intro j mem
  have nodup := v.1
  have free : j ∉ s.sleep := by
    simp [live, routes, List.nodup_append] at nodup mem
    grind
  simp [free, blocked]

/-- Each attempt costs more than sleeping. Notification pays for waking
one sleeper. The estimate includes a final callback return. -/
def budget (s : Lock T) := 5*s.test.length + 4*s.owner.length + 4*s.sleep.length +
  3*s.notify.length + s.callbacks.length

/-- At least one operation can advance. In particular sleeping callers
cannot be the only remaining work between clear and notify. -/
theorem enabled (v : Valid s) (busy : live s ≠ []) : ∃ t, Step s t := by
  suffices ∃ t, Move s t by
    obtain ⟨t, act⟩ := this
    exact ⟨t, s, ⟨.refl _, rfl, .refl _, .refl _, .refl _⟩, act⟩
  obtain ⟨ts,os,ss,ns,cs⟩ := s
  cases os with
  | cons i tail =>
    have zero := v.2.1
    simp at zero
    subst tail
    exact ⟨_, .clear ..⟩
  | nil =>
    cases ts with
    | cons => exact ⟨_, .take ..⟩
    | nil =>
      cases ns with
      | cons => cases ss with
        | cons => exact ⟨_, .wake ..⟩
        | nil => exact ⟨_, .notify ..⟩
      | nil =>
        cases cs with
        | cons => exact ⟨_, .finish ..⟩
        | nil => simp_all [Valid, live, routes]

/-- Adding flag waits cannot close a new deadlocked group if runnable
lock paths do not wait on clients. External waits include receiver and
scheduler dependencies with their actual routes. -/
theorem combined {C : Type} (v : Valid s) (external : Waits T C)
    (free : ∀ i ∈ routes s, ∀ c, ¬ external.blockedOn i c)
    (safe : ¬ CppDeadlock external) :
    ¬ CppDeadlock (Condition := Option C) (Thread := T)
      ⟨fun i c => match c with
        | none => i ∈ s.sleep
        | some x => external.blockedOn i x,
       fun c r => match c with
        | none => (waits s).route () r
        | some x => external.route x r⟩ := by
  rintro ⟨group, someMember, closed⟩
  have outsideGroup : ∀ i ∈ routes s, ¬ group i := by
    intro i mem g
    obtain ⟨c, blocked, _⟩ := closed i g
    cases c with
    | some x => exact free i mem x blocked
    | none =>
      change i ∈ s.sleep at blocked
      have nodup := v.1
      simp [live, routes, List.nodup_append] at nodup mem
      grind
  apply safe
  refine ⟨group, someMember, ?_⟩
  intro i g
  obtain ⟨c, blocked, possible, trapped⟩ := closed i g
  cases c with
  | some x => exact ⟨x, blocked, possible, trapped⟩
  | none =>
    obtain ⟨r, hr⟩ := possible
    obtain ⟨j, dep, member⟩ := trapped r hr
    change (waits s).route () r at hr
    rw [hr.1] at dep
    exact (outsideGroup j dep member).elim

/-- A finite contention window cannot contain infinitely many lock steps. -/
theorem decreases (act : Step s t) : budget t < budget s := by
  obtain ⟨u, ⟨a,b,c,d,e⟩,m⟩ := act
  have eq : budget s = budget u := by
    simp only [budget, a.length_eq, b, c.length_eq, d.length_eq, e.length_eq]
  rw [eq]
  cases m <;> simp [budget] <;> omega

/-- With no further arrivals, fair service of enabled lock operations and
returning callbacks eventually finish all callers. -/
theorem finishes (run : Nat → Lock T) (n : Nat)
    (fair : ∀ k ≥ n, live (run k) ≠ [] →
      ∃ m > k, Step (run k) (run m)) : ∃ m ≥ n, live (run m) = [] := by
  apply Progress.reachesGoal Nat.lt_wfRel.wf (fun k => budget (run k))
  intro k le busy
  obtain ⟨m, lt, act⟩ := fair k le busy
  exact ⟨m, lt, decreases act⟩

/-- Callers whose bounded update is still due. -/
def pending (s : Lock T) := s.test ++ s.owner ++ s.sleep

/-- Only the owner clearing the flag can remove an outstanding update. -/
theorem clearOnly (step : Step s t) (i : T) (before : i ∈ pending s) (after : i ∉ pending t) :
    s.owner = [i] ∧ t.owner = [] := by
  obtain ⟨u, ⟨a,b,c,_,_⟩,act⟩ := step
  rw [b]
  have mem : i ∈ pending u :=
    ((a.append (List.Perm.of_eq b)).append c).mem_iff.mp before
  clear before a b c
  cases act <;> simp_all [pending] <;> grind

/-- A finite contention window for a pending release. Identity tags refer
to calls. At a clear the queue update has already taken effect. Other
operations may also use the flag. The projection omits unrelated ticks. -/
structure Window (h : GateProtocol.History T) (i : T) (start : Nat) where
  lock : Nat → Lock T
  beginAt : Nat
  later : start ≤ beginAt
  waiting : i ∈ pending (lock beginAt)
  valid : Valid (lock beginAt)
  schedule : ∀ k ≥ beginAt, ∀ u, Step (lock k) u →
    ∃ m > k, Step (lock k) (lock m) ∧
      ((lock k).owner = [i] → (lock m).owner = [] → GateProtocol.Released h i m)

/-- Once arrivals settle, a scheduled release cannot be overtaken forever
by other updates, even if notify_one selects sleepers arbitrarily. -/
theorem released {h : GateProtocol.History T} {i : T} {start : Nat} (w : Window h i start) :
    ∃ m ≥ start, GateProtocol.Released h i m := by
  have aux (fuel k : Nat) (le : w.beginAt ≤ k) (bound : budget (w.lock k) ≤ fuel)
      (v : Valid (w.lock k)) (mem : i ∈ pending (w.lock k)) :
      ∃ m ≥ start, GateProtocol.Released h i m := by
    induction fuel generalizing k with
    | zero =>
      obtain ⟨_, act⟩ := enabled v (by simp [live, pending] at mem ⊢; grind)
      have lt := decreases act
      omega
    | succ fuel ih =>
      have busy : live (w.lock k) ≠ [] := by
        simp [live, pending] at mem ⊢
        grind
      obtain ⟨u, step⟩ := enabled v busy
      obtain ⟨m, later, act, link⟩ := w.schedule k le u step
      by_cases still : i ∈ pending (w.lock m)
      · have lt := decreases act
        exact ih m (by omega) (by omega) (preserve v act) still
      have clear := clearOnly act i mem still
      exact ⟨m, Nat.le_trans w.later (by omega), link clear.1 clear.2⟩
  exact aux _ w.beginAt (Nat.le_refl _) (Nat.le_refl _) w.valid w.waiting

end Gates.SynchronizedValue
