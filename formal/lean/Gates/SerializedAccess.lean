-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import Gates.GateClient

/-!
# serialized_access

Model within(scope, upstream | then/let_value(invoke)). The sender
contracts are inputs. A body can start only after successful entry.
The scope starts exit after a terminal body signal. Inner completion
and returning from the function that constructed the sender are distinct.
-/

namespace Gates.SerializedAccess

open GateProtocol GateTransitions

variable {Id Value : Type} {h : History Id} {i : Id} {n : Nat}

/-- A predecessor can bypass the function with an error or stop. -/
inductive Bypass where
  | error | stopped

/-- All terminal paths, including errors raised while invoking the function. -/
inductive Result where
  | value | error | stopped

/-- The active part includes invocation and any outstanding inner sender. -/
inductive Phase where
  | upstream
  | calling
  | inner
  | skipped (signal : Bypass)
  | finished (signal : Result)

/-- Function invocation is remembered after completion. -/
def called : Phase → Prop
  | .calling | .inner | .finished _ => True
  | _ => False

/-- A terminal body result permits the scope to begin exit. -/
def terminal : Phase → Prop
  | .finished _ | .skipped _ => True
  | _ => False

/-- A local sender step. The value path chooses then or let_value.
Synchronous invocation can also fail before an inner operation starts. -/
inductive Step (async : Bool) (entered : Prop) : Phase → Phase → Prop where
  | idle (p) : Step async entered p p
  | skip (r) (ready : entered) : Step async entered .upstream (.skipped r)
  | invoke (ready : entered) : Step async entered .upstream .calling
  | finish (sync : async = false) : Step async entered .calling (.finished .value)
  | fail : Step async entered .calling (.finished .error)
  | launch (bind : async = true) : Step async entered .calling .inner
  | complete (r) : Step async entered .inner (.finished r)

/-- Projection of the adaptor on the gate clock, with idle ticks for local
sender operations. An unsuccessful enter never starts the predecessor. -/
structure Body (h : History Id) (i : Id) where
  async : Bool
  phase : Nat → Phase
  initial : phase 0 = .upstream
  next : ∀ k, Step async (Seen h (.enter i) k) (phase k) (phase (k+1))
  withinScope : ∀ k, h k = .startExit i → terminal (phase k)

variable (body : Body h i)

private theorem stable {a p q} {ready : Prop} (act : Step a ready p q) (done : terminal p) :
    terminal q := by cases act <;> simp_all [terminal]

/-- Every invocation has an enter value as its source. -/
theorem source (n : Nat) (invoked : called (body.phase n)) : Seen h (.enter i) n := by
  induction n with
  | zero => simp [body.initial, called] at invoked
  | succ k ih =>
    apply seenMono (n := k) _ (by omega)
    have act := body.next k
    generalize body.phase k = p, body.phase (k+1) = q at act ih invoked
    cases act <;> simp_all [called]

/-- On busy_error the function cannot have run, even at a later prefix. -/
theorem busySkips (law : Legal h) (fail : Seen h (.acquire i false) n) (m : Nat) :
    ¬ called (body.phase m) := by
  intro invoked
  obtain ⟨k, lt, enter⟩ := source body m invoked
  exact (failed law (seenMono fail (Nat.le_max_left n m))).2.1
    (seenMono (law.enter enter).1 (show k ≤ max n m by omega))

/-- The synchronous body never has a live inner operation. -/
theorem synchronous (sync : body.async = false) (n : Nat) : body.phase n ≠ .inner := by
  induction n with
  | zero => simp [body.initial]
  | succ k ih =>
    have act := body.next k
    generalize body.phase k = p, body.phase (k+1) = q at act ih ⊢
    cases act <;> simp_all

/-- Once exit has started, the body remains terminal. -/
theorem exitAfterCompletion (started : Seen h (.startExit i) n) : terminal (body.phase n) := by
  induction n with
  | zero => simp [Seen] at started
  | succ k ih =>
    apply stable (body.next k)
    obtain ⟨m, lt, event⟩ := started
    by_cases same : m = k
    · exact body.withinScope k (same ▸ event)
    exact ih ⟨m, by omega, event⟩

/-- The protected interval includes the entire asynchronous inner operation,
even after the invoking function has returned. -/
theorem covered (law : Legal h) (active : body.phase n = .calling ∨ body.phase n = .inner) :
    Holding h i n := by
  obtain ⟨k, lt, enter⟩ := source body n (by rcases active with eq | eq <;> simp [eq, called])
  refine ⟨seenMono (law.enter enter).1 (by omega), ?_⟩
  rintro ⟨_, j, le, rel⟩
  have done := exitAfterCompletion body (seenMono (law.release rel).2.1 (Nat.le_of_lt le))
  rcases active with eq | eq <;> simp [eq, terminal] at done

/-- All actual accesses must occur inside the body. This excludes escaping
pointers and other unprotected aliases. -/
def Contained (b : ∀ i, Body h i) (access : Nat → Id → Prop) :=
  ∀ k i, access k i → (b i).phase k = .calling ∨ (b i).phase k = .inner

/-- Conflicting accesses cannot overlap for either implementation. -/
theorem noOverlap {c : Calls Id} {join promises} (run : Run c join h promises)
    (b : ∀ i, Body h i) (access : Nat → Id → Prop) (inside : Contained b access) (k : Nat) :
    Compatible c.reader (access k) :=
  protectedJobs run k _ (fun j live => covered (b j) run.toLegal (inside k j live))

/-- Client obligations at observable boundaries. Writes may temporarily
break the invariant inside exclusive work. Their final state restores it
on every completion path. Reader-only intervals leave the value unchanged. -/
inductive Commit (c : Calls Id) (write : Id → Result → Value → Value → Prop)
    (access : Nat → Id → Prop) : Value → Value → Prop where
  | observe (k i v) (active : access k i) (reader : c.reader i) :
      Commit c write access v v
  | update (k i r v w) (active : access k i) (writer : ¬ c.reader i)
      (change : write i r v w) : Commit c write access v w

/-- At every completed operation boundary the invariant holds, provided
exclusive updates restore it on value, error and stopped paths. -/
theorem invariant {c : Calls Id} {join promises} (run : Run c join h promises)
    (b : ∀ i, Body h i) (access : Nat → Id → Prop) (inside : Contained b access)
    (write : Id → Result → Value → Value → Prop) (safe : Value → Prop)
    (restore : ∀ k i r v w, access k i → (∀ j, access k j → j = i) →
      write i r v w → safe v → safe w)
    {v w} (initial : safe v) (path : Composition.Path (Commit c write access) v w) : safe w := by
  induction path with
  | start => exact initial
  | next _ commit ih =>
    cases commit with
    | observe => exact ih
    | update k i r _ _ active writer change =>
      refine restore k i r _ _ active ?_ change ih
      intro j live
      exact ((noOverlap run b access inside k) j i live active).resolve_right (fun x => writer x.2)

end Gates.SerializedAccess
