# beman.gates: Asynchronous synchronization primitives

<!--
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
-->

<!-- markdownlint-disable line-length -->
[![Library Status](https://raw.githubusercontent.com/bemanproject/beman/refs/heads/main/images/badges/beman_badge-beman_library_under_development.svg)](https://github.com/bemanproject/beman/blob/main/docs/beman_library_maturity_model.md#the-beman-library-maturity-model)
[![Continuous Integration Tests](https://github.com/bemanproject/gates/actions/workflows/ci_tests.yml/badge.svg)](https://github.com/bemanproject/gates/actions/workflows/ci_tests.yml)
[![Lint Check (pre-commit)](https://github.com/bemanproject/gates/actions/workflows/pre-commit-check.yml/badge.svg)](https://github.com/bemanproject/gates/actions/workflows/pre-commit-check.yml)
[![Coverage](https://coveralls.io/repos/github/bemanproject/gates/badge.svg?branch=main)](https://coveralls.io/github/bemanproject/gates?branch=main)
![Standard Target](https://github.com/bemanproject/beman/blob/main/images/badges/cpp29.svg)

<!-- markdownlint-restore -->

`beman.gates` is (... TODO: description).

**Implements**: `std::todo` proposed in [TODO (P4215R0)](https://wg21.link/P4215R0).

**Status**: [Under development and not yet ready for production use.](https://github.com/bemanproject/beman/blob/main/docs/beman_library_maturity_model.md#under-development-and-not-yet-ready-for-production-use)

## License

`beman.gates` is licensed under the Apache License v2.0 with LLVM Exceptions.

## Usage

TODO

Full runnable examples can be found in [`examples/`](examples/).

## Formal checks

See [how to run the formal checks](formal/README.md) and [what they establish](docs/formal-verification.md).

## Dependencies

### Build Environment

This project requires at least the following to build:

* A C++ compiler that conforms to the C++20 standard or greater
* CMake 3.30 or later
* (Test Only) GoogleTest

You can disable building tests by setting CMake option `BEMAN_GATES_BUILD_TESTS` to
`OFF` when configuring the project.

### Supported Platforms

| Compiler   | Version | C++ Standards | Standard Library  |
|------------|---------|---------------|-------------------|
| GCC        | 16-14   | C++26, C++23  | libstdc++         |
| Clang      | 23-19   | C++26, C++23  | libstdc++, libc++ |
| Clang      | 18      | C++26, C++23  | libc++            |
| Clang      | 18      | C++23         | libstdc++         |
| AppleClang | latest  | C++26, C++23  | libc++            |
| MSVC       | latest  | C++23         | MSVC STL          |

### Tracy profiling

Set the CMake option `BEMAN_GATES_ENABLE_TRACY=ON` to enable Tracy support.
It is disabled by default; disabled builds do not fetch, include, or link Tracy.

Callers can include `<beman/gates/config.hpp>` and use
`BEMAN_GATES_ENABLE_PROFILING()` to conditionally compile profiling-specific state
or supporting code without depending on the selected backend. This macro is
derived from `BEMAN_GATES_ENABLE_TRACY`; it is not a separate CMake option.
It is `0` when profiling is disabled, including when no generated configuration
header is available. Module consumers must include the configuration header
explicitly because importing a module does not expose macros.

When enabled, gates reuses an existing `Tracy::TracyClient` target or searches for
an installed `Tracy` CMake package. Otherwise, it fetches Tracy v0.13.1 at a pinned
commit. Linking to `beman::gates` propagates Tracy's include directories, compile
definitions (including `TRACY_ENABLE`), and client library to your application.
Use the matching Tracy profiler version to capture traces.

Installing a Tracy-enabled build records `Tracy` as a package dependency. Consumers
of that installation must also have the Tracy client package available.

## Development

See the [Contributing Guidelines](CONTRIBUTING.md).

## Integrate beman.gates into your project

### Build

You can build gates using a CMake workflow preset:

```bash
cmake --workflow --preset gcc-release
```

To list available workflow presets, you can invoke:

```bash
cmake --list-presets=workflow
```

For details on building beman.gates without using a CMake preset, refer to the
[Contributing Guidelines](CONTRIBUTING.md).

### Installation

#### Vcpkg

The preferred way to install gates is via vcpkg. To do so, after installing vcpkg
itself, you need to add support for the Beman project's [vcpkg
registry](https://github.com/bemanproject/vcpkg-registry) by configuring a
`vcpkg-configuration.json` file (which gates [provides](vcpkg-configuration.json)).

Then, simply run `vcpkg install beman-gates`.

#### Manual

To install beman.gates globally after building with the `gcc-release` preset, you can
run:

```bash
sudo cmake --install build/gcc-release
```

Alternatively, to install to a prefix, for example `/opt/beman`, you can run:

```bash
sudo cmake --install build/gcc-release --prefix /opt/beman
```

This will generate the following directory structure:

```txt
/opt/beman
├── include
│   └── beman
│       └── gates
│           ├── gates.hpp
│           └── ...
└── lib
    └── cmake
        └── beman.gates
            ├── beman.gates-config-version.cmake
            ├── beman.gates-config.cmake
            └── beman.gates-targets.cmake
```

### CMake Configuration

If you installed beman.gates to a prefix, you can specify that prefix to your CMake
project using `CMAKE_PREFIX_PATH`; for example, `-DCMAKE_PREFIX_PATH=/opt/beman`.

You need to bring in the `beman.gates` package to define the `beman::gates` CMake
target:

```cmake
find_package(beman.gates REQUIRED)
```

You will then need to add `beman::gates` to the link libraries of any libraries or
executables that include `beman.gates` headers.

```cmake
target_link_libraries(yourlib PUBLIC beman::gates)
```

### Using beman.gates

To use `beman.gates` in your C++ project,
include an appropriate `beman.gates` header from your source code.

```c++
#include <beman/gates/gates.hpp>
```
