// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

#ifndef BEMAN_GATES_EXT_CANCELLABLE_SERIAL_GATE_HPP
#define BEMAN_GATES_EXT_CANCELLABLE_SERIAL_GATE_HPP

#include <beman/gates/config.hpp>

#if BEMAN_GATES_USE_MODULES() && !defined(BEMAN_GATES_INCLUDED_FROM_INTERFACE_UNIT)
import beman.gates;
#else
    #include <beman/gates/serial_gate.hpp>
    #include <beman/gates/detail/generic_sender.hpp>
    #include <beman/execution/execution.hpp>
    #include <beman/execution/stop_token.hpp>

    #ifndef BEMAN_HAS_IMPORT_STD
        #include <type_traits>
        #include <utility>
    #endif

namespace beman::gates {

namespace detail {
namespace ex = ::beman::execution;

/// An entry operation that checks for a stop request once, when started.
template <typename Receiver>
struct check_stop_state {
    using operation_state_concept = ex::operation_state_tag;

    /// The receiver awaiting the result of the check.
    std::remove_cvref_t<Receiver> receiver;
    /// The gate's stop source, borrowed until the check.
    const ex::inplace_stop_source* source;

    /// Completes `receiver` inline with `set_stopped()` if `source` has a stop request, or with a no-op exit sender
    /// otherwise.
    void start() & noexcept {
        if (source->stop_requested()) {
            ex::set_stopped(std::move(receiver));
        } else {
            ex::set_value(std::move(receiver), ex::just());
        }
    }
};

/// Returns an enter-scope sender that checks `source` on entry and has a no-op exit.
///
/// - Requires: `source` remains alive through each stop check.
inline ex::enter_scope_sender auto check_stop(const ex::inplace_stop_source& source) noexcept {
    using signatures = ex::completion_signatures<ex::set_value_t(decltype(ex::just())), ex::set_stopped_t()>;
    return generic_sender<const ex::inplace_stop_source*, signatures, check_stop_state>{&source};
}
} // namespace detail

/// A gate that grants exclusive access to one operation at a time and supports permanent cancellation.
///
/// After reserving the gate, an acquisition checks once for a stop request. If it observes a request, it
/// releases the gate before signaling `set_stopped()`. Otherwise it delivers an exit sender that releases the gate
/// when run.
///
/// - Requires: The gate outlives the operations that use it.
/// - Requires: Run the exit sender from each successful acquisition exactly once.
struct cancellable_serial_gate {
    /// Permanently requests cancellation and returns `true` iff this call made the first request.
    ///
    /// Queued acquisitions wait their turn to check for cancellation. Acquisitions that have passed the check are
    /// unaffected, even if their protected work has yet to start.
    bool request_stop() { return source_.request_stop(); }

    /// Returns an enter-scope sender that requests exclusive access when started, queuing if the gate is busy.
    [[nodiscard]] ::beman::execution::enter_scope_sender auto acquire() noexcept {
        return ::beman::execution::nest_scopes(gate_.acquire(), detail::check_stop(source_));
    }

    /// Returns an enter-scope sender that attempts to reserve the gate without queuing when started.
    ///
    /// If the gate is busy, the attempt completes with `set_error(busy_error{})` even after `request_stop()`.
    /// Otherwise it behaves like `acquire()`.
    [[nodiscard]] ::beman::execution::enter_scope_sender auto try_acquire() noexcept {
        return ::beman::execution::nest_scopes(gate_.try_acquire(), detail::check_stop(source_));
    }

  private:
    /// The gate that serializes protected work.
    serial_gate gate_;
    /// The stop source shared by all acquisitions.
    ::beman::execution::inplace_stop_source source_;
};

} // namespace beman::gates
#endif
#endif
