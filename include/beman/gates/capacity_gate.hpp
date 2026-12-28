// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

#ifndef BEMAN_GATES_CAPACITY_GATE_HPP
#define BEMAN_GATES_CAPACITY_GATE_HPP

#include <beman/gates/config.hpp>

#if BEMAN_GATES_USE_MODULES() && !defined(BEMAN_GATES_INCLUDED_FROM_INTERFACE_UNIT)
import beman.gates;
import beman.execution;
#else
    #include <beman/gates/detail/capacity_queue.hpp>
    #include <beman/gates/detail/profiling.hpp>
    #include <beman/gates/detail/scope_over_queue.hpp>

    #include <beman/execution/execution.hpp>
#endif

#ifndef BEMAN_HAS_IMPORT_STD
    #include <cstddef>
    #include <limits>
#endif

namespace beman::gates {

namespace detail {

/// Adapts a capacity queue to ordinary or speculative scope entry.
///
/// Entry and release follow the corresponding `capacity_queue` contracts.
template <bool Speculative>
struct capacity_queue_access_trait {
    /// The queue that reserves one slot per scope.
    using queue_type = capacity_queue;
    /// Whether entry reports a busy gate when all slots are reserved.
    static constexpr bool speculative = Speculative;

    /// Starts `task` inline if a slot is free, or queues it for later admission.
    static void acquire(queue_type* queue, task_base* task)
        requires(!Speculative)
    {
        BEMAN_GATES_PROFILE_SCOPE_NAMED("capacity_gate::acquire");
        queue->enqueue(task);
    }

    /// Starts `task` and returns `true` if a slot is available, or returns `false` without queuing it.
    static bool try_acquire(queue_type* queue, task_base* task)
        requires Speculative
    {
        BEMAN_GATES_PROFILE_SCOPE_NAMED("capacity_gate::try_acquire");
        return queue->try_enqueue(task);
    }

    /// Releases the exiting scope's slot and returns a waiting task with that slot reserved, or `nullptr` if none.
    static task_base* release_and_admit(queue_type* queue) {
        BEMAN_GATES_PROFILE_SCOPE_NAMED("capacity_gate::release_and_admit");
        return queue->release();
    }
};

} // namespace detail

/// A gate that allows up to its configured capacity of concurrent scopes.
///
/// A slot is reserved from admission until the exit operation starts. Admission can precede
/// delivery of the enter completion. The order of entry is unspecified.
///
/// - Requires: The gate outlives all uses of its senders and all scopes entered through it.
/// - Requires: For each successful entry, the caller starts the corresponding exit operation exactly once.
struct capacity_gate {
    /// Returns the largest number of slots a gate can support.
    static constexpr std::size_t max() noexcept { return (std::numeric_limits<std::size_t>::max)(); }

    /// An idle gate with `capacity` slots, or one slot if `capacity == 0`.
    explicit capacity_gate(std::size_t capacity) noexcept : queue_(capacity == 0 ? 1 : capacity) {}

    capacity_gate(const capacity_gate&) = delete;
    capacity_gate(capacity_gate&&)      = delete;

    /// Returns an enter-scope sender that reserves a slot on start or queues the request until a slot is available.
    [[nodiscard]] inline ::beman::execution::enter_scope_sender auto acquire() noexcept {
        return detail::scope_over_queue<detail::capacity_queue_access_trait<false>>(&queue_);
    }

    /// Returns an enter-scope sender that tries to reserve a slot without waiting.
    ///
    /// If all slots are reserved when entry is attempted, the sender completes with `set_error(busy_error{})`
    /// and leaves no pending request.
    [[nodiscard]] inline ::beman::execution::enter_scope_sender auto try_acquire() noexcept {
        return detail::scope_over_queue<detail::capacity_queue_access_trait<true>>(&queue_);
    }

  private:
    /// The slots and pending entry requests for this gate.
    detail::capacity_queue queue_;
};

} // namespace beman::gates

#endif
