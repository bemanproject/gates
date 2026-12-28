-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import Gates.SerialGate

/-!
# Shared access inferred from P4367

The reader joining policy can inspect the reservation state. Selection is
otherwise arbitrary subject to the capacity and no-stall rules. P4367 does
not mandate a preference between readers and writers.
-/

namespace Gates.SharedSerialGate

open GateTransitions GateProtocol

variable {Id : Type} {h : History Id} {b : Nat → Id → Prop}
    {c : Calls Id} {join : State Id → Prop}

/-- Serial and shared gates use the same event rules. Disable the joining
policy when the request domain has no readers. -/
def HistoryOf (c : Calls Id) (join : State Id → Prop) (h : History Id)
    (b : Nat → Id → Prop) :=
  Run c (fun s => join s ∧ ∃ i, c.reader i) h b

/-- Exclusive-only histories agree in both directions, with the same promises and batches. -/
theorem exclusiveOnly (spec : Id → Prop) (policy : State Id → Prop) :
    HistoryOf (SerialGate.calls spec) policy h b ↔ SerialGate.HistoryOf spec h b := by
  simp [HistoryOf, SerialGate.calls, SerialGate.HistoryOf]

/-- RW1-RW2. An exclusive owner excludes every other holder and every outstanding promise. -/
theorem exclusion (run : HistoryOf c join h b) {n : Nat} {i j : Id}
    (writer : ¬ c.reader i) (owner : Holding h i n)
    (other : Reserved (snapshot h b n) j) : i = j :=
  ((invariant run n).fits i j (.inl owner) other).resolve_right (fun both => writer both.1)

/-- RW3. Two ordinary readers can acquire and both be admitted before either releases.
This reachability witness uses the reservation projection with unrestricted reader joining. -/
theorem readerOverlap :
    let calls : Calls Bool := ⟨fun _ => True, fun _ => False⟩
    ∃ s, Composition.Path (fun a d => ∃ e, Step calls (fun _ => True) a e d) initial s ∧
      s.held false ∧ s.held true := by
  intro calls
  let add := fun s i => enqueue s i (Eligible calls (fun _ => True) s i)
  let a := grant (add initial false) false
  let both := grant (add a true) true
  refine ⟨both, ?_, .inl (.inr rfl), .inr rfl⟩
  have now (s : State Bool) (i : Bool) : (add s i).owed i :=
    .inr ⟨rfl, .inr ⟨trivial, trivial, fun _ _ => trivial⟩⟩
  exact .next (.next (.next (.next .start
    ⟨_, .acquire initial false (fun bad => False.elim bad)⟩)
    ⟨_, .admit _ false (now initial false)⟩)
    ⟨_, .acquire a true (fun bad => False.elim bad)⟩)
    ⟨_, .admit _ true (now a true)⟩

/-- The inferred signature contract covers both modes and both kinds of acquisition,
with an independently chosen exit type for each combination. -/
theorem scopeSignatures {T E : Type} [DecidableEq T] (enterEnv exitEnv : E)
    (exitType : Bool → Bool → T) (busy exceptionPtr : T) (shared spec : Bool) :
    let x := exitType shared spec
    let model := SerialGate.senders E busy exceptionPtr
    model.getSigs (.enter x spec) (some enterEnv) =
      .sigs (SerialGate.signatures busy (.enter x spec)) ∧
    (∀ sig : StdExec.Sig T, sig ∈ (SerialGate.signatures busy (.enter x spec)).list ↔
      sig = .value [x] ∨ (spec = true ∧ sig = .error busy)) ∧
    model.getSigs (.exit x) (some exitEnv) = .sigs (StdExec.Sigs.singleton (.value [])) :=
  SerialGate.scopeSignatures enterEnv exitEnv _ busy exceptionPtr spec

end Gates.SharedSerialGate
