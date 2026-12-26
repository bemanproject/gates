# Formal checks for beman.gates

<!-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception -->

The Lean and TLA+ checks run independently of the C++ build.
See [what the checks establish](../docs/formal-verification.md) for the properties and assumptions of each model.

The paper models live directly in [tla/](tla/). Implementation models and
their configurations live in [tla/impl/](tla/impl/). Both use the same
[manifest](tla/expected.tsv). Keep filenames unique across both directories
because CMake copies all models into one directory for the runner.

## Run locally

On Linux or macOS, use CMake 3.30 or later and Git with sparse checkout
support. The Lean target needs `lake` on `PATH`. With
[elan](https://github.com/leanprover/elan), Lake automatically selects the
[specified Lean toolchain](lean/lean-toolchain). The TLA+ target needs Bash
and Java on `PATH`. CI uses Java 21.

If you installed elan but your shell cannot find `lake`, load elan's
environment in the current Bash or Zsh session before configuring CMake.

```sh
source ~/.elan/env
```

From the repository root, run both checks with the following commands.

```sh
cmake -S formal -B build/formal
cmake --build build/formal --target check-formal
```

To run one check, use `check-lean` or `check-tla` in place of `check-formal`.
After a successful build, `check-lean` prints the docstrings of documented
theorems in the gates library, including on cached builds.
Warnings fail the Lean build. The TLA+ target lists each selected configuration's
`INVARIANT` and `PROPERTY` directives before running TLC. For definitions that
span multiple lines, consult the model for the full expression.

The first TLA+ run downloads the pinned TLC jar
and verifies its SHA-256 digest. To supply the same jar locally, set
`TLA2TOOLS_JAR` to its absolute path.

CMake stages the files under the build directory. Edit the sources under
`formal/` and rerun the build target to refresh the copies. After a build,
you can also run the tools directly there.

```sh
(cd build/formal/lean && lake build --wfail)
(cd build/formal/tla && bash check.sh SerialGateDoubleAdmit)
```

## Dependencies

[StdExecFormal.cmake](cmake/StdExecFormal.cmake) checks out only `formal/`
from a pinned revision of [cplusplus/sender-receiver](https://github.com/cplusplus/sender-receiver).
Lake uses the upstream `stdexec_formal` package as a path dependency. TLC uses the
upstream runner and has the upstream TLA+ modules on its search path.

To work against a local checkout, specify its repository root at configure time.

```sh
cmake -S formal -B build/formal-local -DSENDER_RECEIVER_SOURCE_DIR=../sender-receiver
cmake --build build/formal-local --target check-formal
```

When updating the revision, keep the Lean toolchain aligned with sender-receiver.
Update the TLC version and checksum together in [TlaTools.cmake](cmake/TlaTools.cmake).

## CI and expected outcomes

The [formal workflow](../.github/workflows/ci_formal.yml) checks changes to
this directory or the workflow. Pull requests run the fast TLC tier. Pushes
to main run all configurations. Manual runs can select either tier.

Record each configuration in [expected.tsv](tla/expected.tsv) with its base
name, module, expected outcome and tier, separated by tabs. To include the slower
[three-call serial adaptor check](tla/impl/SerializedAccessSerialMixed.cfg)
locally, configure with `-DTLA_TIER=all`.
