-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import StdExec.Sender
import Gates.GateTransitions

/-!
# Serial gate policy and completion signatures

Each element of `T` represents a C++ type. We supply the signatures of the
two enter senders with independent unspecified exit types. Reservation transitions use the common paper model below.
-/

namespace Gates.SerialGate

open StdExec

variable {T : Type} [DecidableEq T]

/-- The sole completion signature of `acquire()` delivers one value of type `exitSender`. -/
def acquire (exitSender : T) : Sigs T :=
  Sigs.singleton (.value [exitSender])

/-- A try delivers its own exit sender on success or a busy error on failure. -/
def tryAcquire (exitSender busyError : T) : Sigs T :=
  (Sigs.singleton (.value [exitSender])).union (Sigs.singleton (.error busyError))

/-- Each operation delivers exactly its own exit sender type
on success. The paper imposes no equality or inequality between the two types. -/
theorem exitValueTypes (ordinaryExit speculativeExit busyError : T) (ts : List T) :
    (ts ∈ (acquire ordinaryExit).valueTypes ↔ ts = [ordinaryExit]) ∧
    (ts ∈ (tryAcquire speculativeExit busyError).valueTypes ↔ ts = [speculativeExit]) := by
  rw [tryAcquire, Sigs.valueTypes_union]
  simp [acquire, Sigs.mem_valueTypes, Sigs.singleton]

/-- The modeled sender operation. Exit types are unspecified by the paper. -/
inductive Sender (T : Type) where
  /-- An enter sender carrying its own unspecified exit type and speculation flag. -/
  | enter (exitType : T) (speculative : Bool)
  /-- The exit sender whose completion has no value arguments. -/
  | exit (exitType : T)

/-- Environment-independent signatures specified by the paper. -/
def signatures (busy : T) : Sender T → Sigs T
  | .enter x false => acquire x
  | .enter x true => tryAcquire x busy
  | .exit _ => Sigs.singleton (.value [])

/-- Upstream sender lookup with identity transformation and no awaitable fallback. -/
def senders (E : Type) (busy exceptionPtr : T) : SenderSpec (Sender T) E T where
  transform s _ := s
  member s _ := some (.sigs (signatures busy s))
  awaitResult _ _ := none
  exceptionPtr := exceptionPtr

/-- The signature part of the scope sender contract, for independent enter and exit environments.
Every success has one exit sender. Only a speculative call can signal busy_error. -/
theorem scopeSignatures {E : Type} (enterEnv exitEnv : E) (x busy exceptionPtr : T) (spec : Bool) :
    (senders E busy exceptionPtr).getSigs (.enter x spec) (some enterEnv) =
      .sigs (signatures busy (.enter x spec)) ∧
    (∀ sig : Sig T, sig ∈ (signatures busy (.enter x spec)).list ↔
      sig = .value [x] ∨ (spec = true ∧ sig = .error busy)) ∧
    (senders E busy exceptionPtr).getSigs (.exit x) (some exitEnv) = .sigs (Sigs.singleton (.value [])) := by
  refine ⟨rfl, ?_, rfl⟩
  intro sig
  cases spec <;> simp [signatures, tryAcquire, acquire, Sigs.mem_union, Sigs.singleton]

open GateTransitions GateProtocol

variable {Id : Type} {h : History Id} {b : Nat → Id → Prop}
    {spec : Id → Prop} {s t : State Id} {i : Id}

/-- All acquisition identifiers are exclusive. -/
def calls (spec : Id → Prop) : Calls Id := ⟨fun _ => False, spec⟩

/-- Serial histories, with no reader joining policy needed. -/
abbrev HistoryOf (spec : Id → Prop) (h : History Id) (b : Nat → Id → Prop) :=
  Run (calls spec) (fun _ => False) h b

/-- S1. At every prefix at most one request holds the gate or has a promise. -/
theorem mutualExclusion (run : HistoryOf spec h b) (n : Nat) :
    ∀ i j, Reserved (snapshot h b n) i → Reserved (snapshot h b n) j → i = j :=
  fun i j a d => ((invariant run n).fits i j a d).resolve_right (fun z => z.1)

/-- S2-S4. A try succeeds exactly on an empty acquisition snapshot. Ordinary acquisition
always succeeds. An initially empty gate immediately owes the caller admission. -/
theorem acquisition {ok : Bool}
    (act : Step (calls spec) (fun _ => False) s (.acquire i ok) t) :
    (ok = true ↔ (spec i → ¬ Terminates s)) ∧ (¬ Terminates s → t.owed i) := by
  simpa [Eligible, calls] using decision act

/-- S5. With waiters, a release selects exactly one of them. With none, it selects nobody. -/
theorem successor {p : Id → Prop} (v : Valid (calls spec) s)
    (act : Step (calls spec) (fun _ => False) s (.release i p) t)
    (disjoint : ¬ s.waiting i) :
    (∀ j, p j → s.waiting j) ∧ ((∃ j, s.waiting j) → ∃ j, p j ∧ ∀ k, p k → k = j) := by
  cases act with
  | other _ quiet => contradiction
  | release _ _ held choice =>
    refine ⟨fun j hj => (choice.queued j hj).1, ?_⟩
    intro waiting
    have only : ∀ j, Reserved s j → j = i :=
      fun j hj => (v.fits j i hj (.inl held)).resolve_right (fun z => z.1)
    have last : ∀ j, ¬ (s.held j ∧ j ≠ i) ∧ ¬ s.owed j := by
      intro j
      exact ⟨fun a => a.2 (only j (.inl a.1)),
        fun a => disjoint (only j (.inr a) ▸ v.subset j a)⟩
    obtain ⟨j, hj⟩ := choice.serve last waiting
    exact ⟨j, hj, fun k hk =>
      (choice.fits k j (.inr (.inr hk)) (.inr (.inr hj))).resolve_right (fun z => z.1)⟩

/-- S6. Distinct work intervals cannot overlap if clients stay within their reservations. -/
theorem nonOverlap (run : HistoryOf spec h b) (n : Nat) (work : Id → Prop)
    (inside : ∀ i, work i → Holding h i n) : ∀ i j, work i → work j → i = j :=
  fun i j a d => (protectedJobs run n work inside i j a d).resolve_right (fun z => z.1)

/-- At the handoff gap even an empty holder set cannot make speculation succeed. -/
theorem gap {p : Id → Prop} {n m : Nat} {a d u : Id}
    (run : HistoryOf spec h b) (release : h n = .release a p)
    (later : n < m) (chosen : p d) (pending : ¬ Admitted h d m)
    (attempt : h m = .acquire u true) (tryCall : spec u) : False := by
  have act := run.step m
  rw [attempt] at act
  exact (acquisition act).1.mp rfl tryCall ((destruction run m).mpr
    ⟨d, selected run.toLegal release later chosen pending⟩)

/-- Concrete reservation trace with an intervening failed try. Identifiers 0 and 1
are ordinary callers, 2 speculates. Callback-only steps are projected away. -/
theorem gapWitness :
    let act := Step (calls (fun i : Nat => i = 2)) (fun _ => False)
    ∃ a b d gap final : State Nat,
      act initial (.acquire 0 true) a ∧ act a (.admit 0) b ∧
      act b (.acquire 1 true) d ∧ act d (.release 0 (fun j => j = 1)) gap ∧
      (∀ j, ¬ gap.held j) ∧ act gap (.acquire 2 false) gap ∧ act gap (.admit 1) final := by
  intro act
  let c := calls (fun i : Nat => i = 2)
  let add := fun s i => enqueue s i (Eligible c (fun _ => False) s i)
  let a := add initial 0
  let b := grant a 0
  let d := add b 1
  let gap := leave d 0 (fun j => j = 1)
  have owed : a.owed 0 := .inr ⟨rfl, .inl (by simp [Terminates, initial])⟩
  have busy : Terminates b := ⟨0, .inl (.inr rfl)⟩
  have no : ¬ Eligible c (fun _ => False) b 1 := fun e =>
    (e.resolve_left (fun empty => empty busy)).1
  refine ⟨a, b, d, gap, grant gap 1, .acquire _ _ (by simp [calls]),
    .admit _ _ owed, .acquire _ _ (by simp [calls]), .release _ _ _ (.inr rfl) ?_,
    ?_, .busy _ _ rfl ?_, .admit _ _ (.inr rfl)⟩
  · have none : ∀ j, ¬ d.owed j := by
      intro j h
      rcases h with ⟨old, ne⟩ | ⟨_, now⟩
      · exact ne (old.resolve_left (fun f => f)).1
      · exact no now
    constructor
    · rintro j rfl
      exact ⟨.inr rfl, none _⟩
    · have only : ∀ j, Reserved gap j → j = 1 := by
        intro j hj
        rcases hj with ⟨h, ne⟩ | h | h
        · exact False.elim (ne (h.resolve_left (fun f => f)))
        · exact False.elim (none j h)
        · exact h
      exact fun i j hi hj => .inl ((only i hi).trans (only j hj).symm)
    · exact fun _ _ => ⟨1, rfl⟩
  · simp [gap, leave, d, add, enqueue, b, grant, a, initial]
  · have waiting : Terminates gap := ⟨1, .inr (.inr rfl)⟩
    exact fun e => (e.resolve_left (fun empty => empty waiting)).1

/-- The selected successor is the very next admission, even with intervening acquisitions.
Thus the direct G14 edge suffices for an exclusive handoff. -/
theorem nextAdmission (run : HistoryOf spec h b) {p : Id → Prop} {j : Id} {n m : Nat}
    (release : h n = .release i p) (selected : p j) (after : n < m)
    (admission : h m = .admit j) :
    n < m ∧ ∀ k, n < k → k < m → ∀ u, h k ≠ .admit u := by
  refine ⟨after, ?_⟩
  intro k nk km u admit
  have pending : ¬ Admitted h j k :=
    fun seen => (run.admit admission).2 (seenMono seen (Nat.le_of_lt km))
  have chosen := (run.handoff release nk selected pending).2 u admit
  have step := run.step n
  rw [release] at step
  have held := (run.release release).1.1
  have one := (successor (invariant run n) step (fun w => w.2 held)).2
    ⟨j, (run.release release).2.2 j selected⟩
  obtain ⟨x, _, unique⟩ := one
  have eq := (unique u chosen).trans (unique j selected).symm
  subst u
  exact (run.admit admission).2 ⟨k, km, admit⟩


/-- For a serial handoff, G14 supplies the edge between the old and new work.
Positions denote events in the history. Client work must bracket the synchronization edge. -/
theorem handoffOrder (run : HistoryOf spec h b) {p : Id → Prop} {j : Id} {n m : Nat}
    (release : h n = .release i p) (selected : p j) (after : n < m)
    (admission : h m = .admit j) {hb sw : Nat → Nat → Prop} {a z : Nat}
    (trans : ∀ {x y w}, hb x y → hb y w → hb x w)
    (sync : ∀ {x y}, sw x y → hb x y)
    (next : ∀ r d u v batch, h r = .release u batch → h d = .admit v → r < d →
      (∀ k, r < k → k < d → ∀ w, h k ≠ .admit w) → sw r d)
    (before : hb a n) (inside : hb m z) : hb a z := by
  have adj := nextAdmission run release selected after admission
  exact workOrder trans sync before (next n m i j p release admission adj.1 adj.2) inside

end Gates.SerialGate
