-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import Gates.RwTaskQueue
import Gates.QueueDrain
import Gates.SerializedAccess
import Gates.SynchronizedValue
import Gates.TaskQueueCompletion

/-!
# Gate refinement and client guarantees

Keep acquisition results, receiver calls and client actions in the visible
projection. The two queue implementations discharge the gate-specific
obligations. Publication, scheduling and behavior of user code are stated
separately. Safety requires no progress assumptions.
-/

namespace Gates.GateRefinement

open GateProtocol GateTransitions

variable {Id Gate Addr : Type} {h : History Id} {c : Calls Id}
    {join : State Id → Prop} {b : Nat → Id → Prop}
    {ids : List Id} {cut : Nat}

/-- The two sources of an observable execution. Decision ticks include
the intermediate admissions of each indivisible queue update. -/
inductive Execution (Gate : Type) (h : History Id) :
    Calls Id → (State Id → Prop) → (Nat → Id → Prop) → Prop where
  | serial {Addr : Type} [DecidableEq Addr] {addr : Id → Addr} {spec : Id → Prop}
      {run : TaskQueueProgress.Schedule addr spec}
      (aligned : TaskQueueHistory.Aligned run h) (scope : QueueDrain.Scope Gate h) :
      Execution Gate h (SerialGate.calls spec) (fun _ => False) (TaskQueueHistory.promise h)
  | shared {c : Calls Id} (t : RwTaskQueue.Trace c h) (scope : QueueDrain.Scope Gate h) :
      Execution Gate h c (RwTaskQueue.policy c) (RwTaskQueue.promises t)

/-- Both implementations give a paper history, including failed acquisitions
and all callback effects. No service or termination premise is needed. -/
theorem history (impl : Execution Gate h c join b) : Run c join h b := by
  cases impl with
  | serial a scope => exact TaskQueueHistory.history a (QueueDrain.dispatch scope)
  | shared t scope => exact RwTaskQueue.history t (QueueDrain.dispatch scope)

/-- A reference transition records every observation, including callbacks
that change no reservation. -/
def observe (c : Calls Id) (join : State Id → Prop)
    (x y : State Id × List (Event Id)) :=
  ∃ e, Step c join x.1 e y.1 ∧ y.2 = x.2 ++ [e]

/-- Every observable implementation prefix is reachable in the paper
transition system with precisely the same event sequence. -/
theorem prefixPath (impl : Execution Gate h c join b) (n : Nat) :
    Composition.Path (observe c join) (initial, [])
      (snapshot h b n, (List.range n).map h) := by
  induction n with
  | zero => rw [(history impl).empty]; exact .start
  | succ k ih =>
    exact .next ih ⟨h k, (history impl).step k, by simp [List.range_succ]⟩

/-- Prefix safety transfers to either implementation for every predicate
on the recorded state and observations. -/
theorem safety (impl : Execution Gate h c join b)
    (safe : State Id × List (Event Id) → Prop)
    (client : ∀ x, Composition.Path (observe c join) (initial, []) x → safe x)
    (n : Nat) : safe (snapshot h b n, (List.range n).map h) :=
  client _ (prefixPath impl n)

/-- An exclusive invocation excludes all other uses of the same protected
object through the lifetime of the inner sender. -/
theorem access (impl : Execution Gate h c join b) (body : ∀ i, SerializedAccess.Body h i)
    (use : Nat → Id → Prop) (inside : SerializedAccess.Contained body use) (k : Nat) :
    Compatible c.reader (use k) :=
  SerializedAccess.noOverlap (history impl) body use inside k

/-- After finite publication, a direct enter has returned or its enter
node belongs to a scheduled drain. Each release has its own exit node.
A client that receives access eventually starts exit. -/
structure Publication (Gate : Type) (h : History Id) : Prop where
  enter : ∀ i n, Admitted h i n → (∃ m, Seen h (.returned i) m) ∨
    QueueDrain.Assigned Gate h (.returned i)
  client : ∀ i n, Seen h (.enter i) n → ∃ m ≥ n, Seen h (.startExit i) m
  exit : ∀ i n, Released h i n → QueueDrain.Assigned Gate h (.exit i)

/-- The implementation-specific scheduling obligations. A weak CAS caller
retries with a refreshed head. Each shared release gets a finite contention
window, including notification and returning callbacks. -/
inductive Scheduled (Gate : Type) (h : History Id) :
    Calls Id → (State Id → Prop) → (Nat → Id → Prop) → Prop where
  | serial {Addr : Type} [DecidableEq Addr] {addr : Id → Addr} {spec : Id → Prop}
      {run : TaskQueueProgress.Schedule addr spec}
      (aligned : TaskQueueHistory.Aligned run h) (scope : QueueDrain.Scope Gate h)
      (retry : ∀ i n, h n = .startExit i →
        Nonempty (TaskQueueRetry.Loop run (n+1) (fun k => ∃ p, h k = .release i p))) :
      Scheduled Gate h (SerialGate.calls spec) (fun _ => False) (TaskQueueHistory.promise h)
  | shared {c : Calls Id} (t : RwTaskQueue.Trace c h) (scope : QueueDrain.Scope Gate h)
      (windows : ∀ i n, h n = .startExit i → Nonempty (SynchronizedValue.Window h i (n+1))) :
      Scheduled Gate h c (RwTaskQueue.policy c) (RwTaskQueue.promises t)

/-- Forget scheduling assumptions when applying a safety theorem. -/
theorem execution (s : Scheduled Gate h c join b) : Execution Gate h c join b := by
  cases s with
  | serial a scope _ => exact .serial a scope
  | shared t scope _ => exact .shared t scope

/-- Fair dispatch and finite interference supply the gate service premises.
Shared admission consumes a finite batch. Lock service and weak CAS progress
are separate ways to discharge the release obligation. -/
theorem service (s : Scheduled Gate h c join b) (pub : Publication Gate h)
    (closed : Progress.Closed h ids cut) : Service h b := by
  have law := (history (execution s)).toLegal
  refine ⟨?_, ?_, pub.client, ?_⟩
  · cases s with
    | serial => exact fun _ n due => ⟨n, Nat.le_refl _, due⟩
    | shared t _ _ => exact RwTaskQueue.grant t
  · intro i n adm
    have returns : ∃ m ≥ n, Seen h (.returned i) m := by
      rcases pub.enter i n adm with ⟨m, seen⟩ | assigned
      · exact ⟨max n m, by omega, seenMono seen (by omega)⟩
      exact QueueDrain.completion assigned n
    obtain ⟨m, le, k, lt, ret⟩ := returns
    exact ⟨m, le, seenMono (law.returned ret).1 (Nat.le_of_lt lt)⟩
  · rintro i n ⟨k, _, start⟩
    cases s with
    | serial a scope retry =>
      obtain ⟨loop⟩ := retry i k start
      obtain ⟨bound, quiet⟩ := TaskQueueCompletion.finiteInterference a
        (QueueDrain.dispatch scope) closed
      obtain ⟨m, _, p, rel⟩ := TaskQueueRetry.commits loop (cut := bound)
        (fun j later _ update => (quiet j later update).elim)
      exact ⟨max n (m+1), by omega, p, m, by omega, rel⟩
    | shared _ _ windows =>
      obtain ⟨window⟩ := windows i k start
      obtain ⟨m, _, rel⟩ := SynchronizedValue.released window
      exact ⟨max n m, by omega, releasedMono rel (by omega)⟩

/-- Every published exit is delivered, including one saved underneath
deferred work in another drain frame. -/
theorem delivery (pub : Publication Gate h) : Progress.ExitDelivery h :=
  fun i n rel => QueueDrain.completion (pub.exit i n rel) n

/-- All successful requests complete under finite submissions and service.
No fairness of selection among readers and writers is required. -/
theorem completes (s : Scheduled Gate h c join b) (pub : Publication Gate h)
    (closed : Progress.Closed h ids cut) {i n} (success : Success h i n) :
    ∃ m ≥ n, Admitted h i m ∧ Released h i m ∧ Seen h (.exit i) m :=
  GateTransitions.completes (history (execution s)) (service s pub closed)
    (delivery pub) closed success

/-- Each successful request gets exactly one exit invocation. The drain
supplies uniqueness and finite publication supplies eventual delivery. -/
theorem exactlyOnce (s : Scheduled Gate h c join b) (pub : Publication Gate h)
    (closed : Progress.Closed h ids cut) {i n} (success : Success h i n) :
    ∃ k, h k = .exit i ∧ ∀ j, h j = .exit i → j = k := by
  obtain ⟨_, _, _, _, k, _, delivered⟩ := completes s pub closed success
  have law := (history (execution s)).toLegal
  refine ⟨k, delivered, ?_⟩
  intro j event
  rcases Nat.lt_trichotomy j k with early | eq | late
  · exact ((law.exit delivered).1 ⟨j, early, event⟩).elim
  · exact eq
  · exact ((law.exit event).1 ⟨k, late, delivered⟩).elim

/-- Every synchronized observation after the two exclusive increments
reads two, independently of whether more work can be scheduled. -/
theorem correctAnswer (impl : Execution Gate h c join b) {a d : Id} (different : a ≠ d)
    (writers : ¬ c.reader a ∧ ¬ c.reader d) (job : GateClient.Counter h a d)
    {k answer} (read : GateClient.Observes job k answer) : answer = 2 :=
  GateClient.correctAnswer (history impl) different writers job read

/-- After both increments complete, an ordinary observer submitted by their
continuation reports two. Visibility of the writes is a client premise. -/
theorem eventuallyTwo (s : Scheduled Gate h c join b) (pub : Publication Gate h)
    (closed : Progress.Closed h ids cut) {a d last : Id} (different : a ≠ d)
    (writers : ¬ c.reader a ∧ ¬ c.reader d) (job : GateClient.Counter h a d)
    {n : Nat} (one : Success h a n) (two : Success h d n)
    (submit : ∀ m, Seen h (.exit a) m → Seen h (.exit d) m →
      ∃ k ok, h k = .acquire last ok ∧ Seen h (.exit a) k ∧ Seen h (.exit d) k)
    (ordinary : ¬ c.speculative last) (reports : Nat → Nat → Prop)
    (report : ∀ m, Seen h (.exit last) m → ∃ k answer, GateClient.Observes job k answer ∧
      reports m answer) : ∃ m, reports m 2 :=
  GateClient.eventuallyTwo (history (execution s)) (service s pub closed)
    (delivery pub) closed different writers job one two submit ordinary reports report

end Gates.GateRefinement
