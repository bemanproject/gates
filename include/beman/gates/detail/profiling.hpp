// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

#ifndef BEMAN_GATES_DETAIL_PROFILING_HPP
#define BEMAN_GATES_DETAIL_PROFILING_HPP

#include <beman/gates/config.hpp>

#if BEMAN_GATES_ENABLE_TRACY()
    #include <tracy/Tracy.hpp>
#endif

#if BEMAN_GATES_ENABLE_TRACY()
    /// Creates a profiling scope for the current code block.
    #define BEMAN_GATES_PROFILE_SCOPE() ZoneScoped

    /// Creates a profiling scope named `name` for the current code block.
    ///
    /// `name` must be a string literal.
    #define BEMAN_GATES_PROFILE_SCOPE_NAMED(name) ZoneScopedN(name)

    /// Creates a profiling scope with color `color` for the current code block.
    #define BEMAN_GATES_PROFILE_SCOPE_C(color) ZoneScopedC(color)

    /// Creates a profiling scope named `name` with color `color` for the current code block.
    ///
    /// `name` must be a string literal.
    #define BEMAN_GATES_PROFILE_SCOPE_NAMED_C(name, color) ZoneScopedNC(name, color)

    /// Adds text formatted according to `fmt` and the additional arguments to the current profiling scope.
    #define BEMAN_GATES_PROFILE_SCOPE_TEXT(fmt, ...) ZoneTextF(fmt __VA_OPT__(, ) __VA_ARGS__)

    /// Adds a tracy message with the content `msg`.
    #define BEMAN_GATES_PROFILE_MESSAGE(msg) TracyMessageL(msg)

    /// Adds a tracy plot with the name `name` and the integer value `value`.
    ///
    /// `name` must be a string literal.
    #define BEMAN_GATES_PROFILE_PLOT_INT(name, value) TracyPlot(name, static_cast<int64_t>(value))

    /// Adds a tracy plot with the name `name` and the floating point value `value`.
    ///
    /// `name` must be a string literal.
    #define BEMAN_GATES_PROFILE_PLOT_FLOATING(name, value) TracyPlot(name, static_cast<double>(value))
#else
    #define BEMAN_GATES_PROFILE_SCOPE()
    #define BEMAN_GATES_PROFILE_SCOPE_NAMED(name)
    #define BEMAN_GATES_PROFILE_SCOPE_C(color)
    #define BEMAN_GATES_PROFILE_SCOPE_NAMED_C(name, color)
    #define BEMAN_GATES_PROFILE_SCOPE_TEXT(fmt, ...)
    #define BEMAN_GATES_PROFILE_MESSAGE(msg)
    #define BEMAN_GATES_PROFILE_PLOT_INT(name, value)
    #define BEMAN_GATES_PROFILE_PLOT_FLOATING(name, value)
#endif

#endif
