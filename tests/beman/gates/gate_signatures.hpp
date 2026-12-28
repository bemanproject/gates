// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

#ifndef BEMAN_GATES_TESTS_GATE_SIGNATURES_HPP
#define BEMAN_GATES_TESTS_GATE_SIGNATURES_HPP

#include <beman/gates/busy_error.hpp>
#include <beman/execution/execution.hpp>

#include <concepts>

namespace beman::gates::tests {

namespace ex = beman::execution;

enum class acquisition { ordinary, speculative };

using scheduler_env = ex::env<ex::prop<ex::get_scheduler_t, ex::inline_scheduler>>;
using stop_env      = ex::env<ex::prop<ex::get_stop_token_t, ex::inplace_stop_token>>;

template <typename ExitSender, typename ExitEnv>
consteval void check_exit_signatures() {
    static_assert(ex::exit_scope_sender_in<ExitSender, ExitEnv>);
    static_assert(std::same_as<ex::completion_signatures_of_t<ExitSender, ExitEnv>,
                               ex::completion_signatures<ex::set_value_t()>>);
}

/// Check the public sender types without assuming a common exit type across acquisitions.
template <typename Sender, acquisition Mode, typename Env>
consteval void check_signatures_in() {
    static_assert(ex::enter_scope_sender_in<Sender, Env>);
    using exit_sender = ex::exit_scope_sender_of_t<Sender, Env>;
    using value       = ex::set_value_t(exit_sender);
    using signatures  = ex::completion_signatures_of_t<Sender, Env>;
    if constexpr (Mode == acquisition::speculative) {
        static_assert(std::same_as<signatures, ex::completion_signatures<value, ex::set_error_t(busy_error)>>);
    } else {
        static_assert(std::same_as<signatures, ex::completion_signatures<value>>);
    }
    check_exit_signatures<exit_sender, ex::env<>>();
    check_exit_signatures<exit_sender, scheduler_env>();
    check_exit_signatures<exit_sender, stop_env>();
}

/// The exit receiver can have a different environment from the enter receiver.
template <typename Sender, acquisition Mode>
consteval void check_signatures() {
    check_signatures_in<Sender, Mode, ex::env<>>();
    check_signatures_in<Sender, Mode, scheduler_env>();
    check_signatures_in<Sender, Mode, stop_env>();
}

} // namespace beman::gates::tests

#endif
