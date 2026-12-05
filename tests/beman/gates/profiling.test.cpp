// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

#include <beman/gates/detail/profiling.hpp>

#include <gtest/gtest.h>

#if !BEMAN_GATES_ENABLE_PROFILING()
    #error "The Tracy integration test requires profiling to be enabled."
#endif

// Emitting events checks the headers, compile definitions, and transitive client linkage.
TEST(Profiling, ClientIntegration) {
    int x = 0;
    BEMAN_GATES_PROFILE_SCOPE();
    BEMAN_GATES_PROFILE_SCOPE_TEXT("plain text");
    BEMAN_GATES_PROFILE_SCOPE_TEXT("x=%d", x);
    BEMAN_GATES_PROFILE_MESSAGE("gates profiling client linked successfully");
    BEMAN_GATES_PROFILE_PLOT_INT("integer counter", x);
    BEMAN_GATES_PROFILE_PLOT_FLOATING("floating counter", 1.5);
    (void)x;
}
