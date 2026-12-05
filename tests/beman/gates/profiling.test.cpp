// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

#include <beman/gates/detail/profiling.hpp>

#include <gtest/gtest.h>

// Enabled builds check client linkage; disabled builds check the no-op macro interface.
TEST(Profiling, ClientIntegration) {
    int x = 0;
    BEMAN_GATES_PROFILE_SCOPE();
    BEMAN_GATES_PROFILE_SCOPE_TEXT("plain text");
    BEMAN_GATES_PROFILE_SCOPE_TEXT("x=%d", x);
    BEMAN_GATES_PROFILE_MESSAGE("gates profiling client linked successfully");
    BEMAN_GATES_PROFILE_PLOT_INT("integer counter", x);
    BEMAN_GATES_PROFILE_PLOT_FLOATING("floating counter", 1.5);
    {
        BEMAN_GATES_PROFILE_SCOPE_NAMED("named scope");
    }
    {
        BEMAN_GATES_PROFILE_SCOPE_C(0xff0000);
    }
    {
        BEMAN_GATES_PROFILE_SCOPE_NAMED_C("colored scope", 0x00ff00);
    }
    (void)x;
}

#if !BEMAN_GATES_ENABLE_PROFILING()
TEST(Profiling, DisabledMacrosDoNotEvaluateArguments) {
    int evaluations = 0;
    BEMAN_GATES_PROFILE_SCOPE_NAMED((++evaluations, "scope"));
    BEMAN_GATES_PROFILE_SCOPE_C(++evaluations);
    BEMAN_GATES_PROFILE_SCOPE_NAMED_C((++evaluations, "scope"), ++evaluations);
    BEMAN_GATES_PROFILE_SCOPE_TEXT("count=%d", ++evaluations);
    BEMAN_GATES_PROFILE_MESSAGE((++evaluations, "message"));
    BEMAN_GATES_PROFILE_PLOT_INT("integer counter", ++evaluations);
    BEMAN_GATES_PROFILE_PLOT_FLOATING("floating counter", static_cast<double>(++evaluations));
    EXPECT_EQ(evaluations, 0);
}
#endif
