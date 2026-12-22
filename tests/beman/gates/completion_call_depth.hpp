// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

#ifndef BEMAN_GATES_TESTS_COMPLETION_CALL_DEPTH_HPP
#define BEMAN_GATES_TESTS_COMPLETION_CALL_DEPTH_HPP

#include <beman/execution/execution.hpp>

#include <algorithm>

namespace beman::gates::tests {

namespace ex = beman::execution;

/// Structure that can keep track of the current and maximum nesting depth.
struct completion_call_depth {
    int current = 0;
    int maximum = 0;
};

/// Returns a sender that measures the completion call depth of the operation.
///
/// - Requires: `depth` lives at least as long as the operation.
inline auto measure_completion_call_depth(completion_call_depth& depth) {
    struct depth_guard {
        explicit depth_guard(completion_call_depth& counters) noexcept : counters{counters} {
            counters.maximum = (std::max)(counters.maximum, ++counters.current);
        }
        depth_guard(const depth_guard&) = delete;
        ~depth_guard() { --counters.current; }
        completion_call_depth& counters;
    };

    return ex::just() | ex::then([&depth]() noexcept { return depth_guard{depth}; }) |
           ex::then([](const depth_guard&) noexcept {});
}

} // namespace beman::gates::tests

#endif
