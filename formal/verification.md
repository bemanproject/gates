# What the formal checks establish

<!-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception -->

The checks cover two small models of [`serial_gate`](../include/beman/gates/serial_gate.hpp).
Neither checks whether the C++ implementation matches the model.
See [Running the checks](README.md#run-locally) for instructions.

## Successful completion types

**Theorem.** `acquire()` and `try_acquire()` have the same set of successful completion signatures.

**Evidence.** The Lean model defines `try_acquire()` by adding a `busy_error`
completion to the signatures of `acquire()`. For all type arguments in the model,
Lean proves [`sameValueTypes`](lean/Gates.lean), which states that both operations
permit exactly the same lists of `set_value` argument types.

**Limitations.** The model supplies the completion signatures explicitly.
It does not derive them from the C++ declarations or determine when the gate is busy.

## Mutual exclusion

**Invariant.** At most one work item may hold a serial gate at any given time.

**Evidence.** TLC checks the [`MutualExclusion` invariant](tla/SerialGate.tla)
for two clients that repeatedly acquire and release the gate. In the
[standard configuration](tla/SerialGate.cfg), the only reachable sets of
holders are `{}`, `{1}` and `{2}`.

The [double admission configuration](tla/SerialGateDoubleAdmit.cfg) lets a
second client enter while the first still holds the gate. The [test runner](tla/expected.tsv)
requires TLC to report a violation of `MutualExclusion`. One counterexample
is `{} -> {1} -> {1, 2}`.

**Limitations.** The model treats admission and release as atomic operations.
It omits the queue implementation, cancellation and receiver invocation.
The check does not establish that a waiting client eventually enters.
