// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

#ifndef BEMAN_GATES_SERIAL_GATE_HPP
#define BEMAN_GATES_SERIAL_GATE_HPP

#include <beman/gates/config.hpp>

#if BEMAN_GATES_USE_MODULES() && !defined(BEMAN_GATES_INCLUDED_FROM_INTERFACE_UNIT)
import beman.gates;
import beman.execution;
#else
    #include <beman/gates/detail/profiling.hpp>
    #include <beman/gates/detail/task_queue.hpp>
    #include <beman/gates/detail/scope_over_queue.hpp>

    #include <beman/execution/execution.hpp>
#endif

namespace beman::gates {

namespace detail {

/// Trait that wraps a `task_queue` and uses it in a non-speculative manner.
struct queue_access_trait {
    using queue_type                  = task_queue;
    static constexpr bool speculative = false;

    static void enqueue(queue_type* queue, task_base* task) {
        BEMAN_GATES_PROFILE_SCOPE_NAMED("serial_gate::enqueue");
        queue->enqueue(task);
    }
    static void on_scope_complete(queue_type* queue) {
        BEMAN_GATES_PROFILE_SCOPE_NAMED("serial_gate::queue scope complete");
        if (auto* next = queue->release()) {
            next->execute_(next);
        }
    }
};

/// Trait that wraps a `task_queue` and uses it in a speculative manner.
struct speculative_queue_access_trait {
    using queue_type                  = task_queue;
    static constexpr bool speculative = true;

    static bool enqueue(queue_type* queue, task_base* task) {
        BEMAN_GATES_PROFILE_SCOPE_NAMED("serial_gate::try_enqueue");
        return queue->try_enqueue(task);
    }
    static void on_scope_complete(queue_type* queue) {
        BEMAN_GATES_PROFILE_SCOPE_NAMED("serial_gate::try_enqueue scope complete");
        if (auto* next = queue->release()) {
            next->execute_(next);
        }
    }
};

} // namespace detail

/// A gate that allows maximum one work item to be executed at a time.
struct serial_gate {
    serial_gate()  = default;
    ~serial_gate() = default;

    serial_gate(const serial_gate&) = delete;
    serial_gate(serial_gate&&)      = delete;

    /// Returns an enter-scope sender that serializes protected work through `*this`.
    [[nodiscard]] inline ::beman::execution::enter_scope_sender auto acquire() noexcept {
        return detail::scope_over_queue<detail::queue_access_trait>(&queue_);
    }

    /// Returns an enter-scope sender that tries to enter `*this` without waiting.
    ///
    /// If the gate cannot be reserved immediately, the enter scope completes with
    /// `set_error(busy_error{})`; otherwise it behaves like acquire().
    [[nodiscard]] inline ::beman::execution::enter_scope_sender auto try_acquire() noexcept {
        return detail::scope_over_queue<detail::speculative_queue_access_trait>(&queue_);
    }

  private:
    /// The queue that serializes work through this gate.
    detail::task_queue queue_;
};

} // namespace beman::gates

#endif
