-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import StdExec.Signatures

/-!
# Completion signatures of a serial gate

Each element of `T` represents a C++ type. We supply the signatures of the
two enter senders explicitly and use `StdExec.Sigs.valueTypes` to compare
their successful completions. The gate's runtime state is outside this model.
-/

namespace Gates.SerialGate

open StdExec

variable {T : Type} [DecidableEq T]

/-- A successful `acquire()` delivers one exit sender through `set_value`. -/
def acquire (exitSender : T) : Sigs T :=
  Sigs.singleton (.value [exitSender])

/-- `try_acquire()` also permits `set_error(busy_error)`. -/
def tryAcquire (exitSender busyError : T) : Sigs T :=
  (acquire exitSender).union (Sigs.singleton (.error busyError))

/-- acquire() and try_acquire() have the same set of successful completion signatures. -/
theorem sameValueTypes (exitSender busyError : T) (ts : List T) :
    ts ∈ (tryAcquire exitSender busyError).valueTypes ↔ ts ∈ (acquire exitSender).valueTypes := by
  rw [tryAcquire, Sigs.valueTypes_union]
  simp [Sigs.mem_valueTypes, Sigs.singleton]

end Gates.SerialGate
