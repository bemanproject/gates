// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

#ifndef BEMAN_GATES_DETAIL_CAPACITY_QUEUE_HPP
#define BEMAN_GATES_DETAIL_CAPACITY_QUEUE_HPP

#include <beman/gates/config.hpp>

#if BEMAN_GATES_USE_MODULES() && !defined(BEMAN_GATES_INCLUDED_FROM_INTERFACE_UNIT)
import beman.gates;
#else
    #include <beman/gates/detail/synchronized_value.hpp>
    #include <beman/gates/detail/task_base.hpp>
#endif

#ifdef BEMAN_HAS_IMPORT_STD
import std;
#else
    #include <cstddef>
    #include <exception>
#endif

namespace beman::gates::detail {

/// A task queue with a fixed number of execution slots.
///
/// Calls may overlap and callbacks may reenter the queue. The order in which tasks start is unspecified.
///
/// - Invariant: Each task holds one slot from admission until `release()`, even before its callback starts.
struct capacity_queue {
    /// An empty queue with `capacity` slots.
    ///
    /// - Requires: `capacity >= 1`.
    explicit capacity_queue(std::size_t capacity) noexcept : capacity_(capacity) {}

    /// Destroys the queue. Calls `std::terminate()` if any slots remain reserved.
    ///
    /// - Requires: All accepted tasks have completed and their slots have been released.
    ~capacity_queue() {
        data_.apply([&](queue_data& data) noexcept {
            if (data.active_ != 0) {
                std::terminate();
            }
        });
    }

    capacity_queue(const capacity_queue&)            = delete;
    capacity_queue& operator=(const capacity_queue&) = delete;

    /// Reserves a free slot and invokes `t->execute_(t)` inline, or queues `t` if all slots are reserved.
    ///
    /// A queued task can start on another thread before `enqueue()` returns.
    ///
    /// - Requires: `t` points to a task with a valid callback and belongs to no intrusive list.
    /// - Requires: `t` remains alive until its callback is invoked.
    /// - Requires: The caller leaves `t->next_` untouched while `t` is queued.
    /// - Requires: The caller arranges exactly one call to `release()` after the task completes.
    void enqueue(task_base* t) noexcept {
        bool admitted = false;
        data_.apply([&](queue_data& data) noexcept {
            if (can_admit(data)) {
                admit(data);
                admitted = true;
            } else {
                add_pending(t, data);
            }
        });
        if (admitted) {
            t->execute_(t);
        }
    }

    /// Reserves a free slot, invokes `t->execute_(t)` inline and returns `true`. If all slots are reserved, returns
    /// `false` without queuing or starting `t`.
    ///
    /// - Requires: `t` points to a task with a valid callback and belongs to no intrusive list.
    /// - Requires: If admitted, `t` remains alive until its callback is invoked.
    /// - Requires: If admitted, the caller arranges exactly one call to `release()` after the task completes.
    [[nodiscard]] bool try_enqueue(task_base* t) noexcept {
        bool admitted = false;
        data_.apply([&](queue_data& data) noexcept {
            admitted = can_admit(data);
            if (admitted) {
                admit(data);
            }
        });

        if (admitted) {
            t->execute_(t);
        }
        return admitted;
    }

    /// Returns a waiting task with the completed task's slot reserved for it, or frees the slot and returns `nullptr`
    /// if no task is waiting.
    ///
    /// The caller must invoke `ready->execute_(ready)` exactly once for each non-null result `ready`.
    ///
    /// - Requires: A completed task still holds a slot.
    /// - Postcondition: A returned task is detached with `next_ == nullptr`.
    [[nodiscard]] task_base* release() noexcept {
        task_base* ready = nullptr;
        data_.apply([&](queue_data& data) noexcept {
            if (data.pending_ != nullptr) {
                ready = pop(data.pending_);
            } else {
                --data.active_;
            }
        });
        return ready;
    }

  private:
    /// The reservations and waiters protected by `data_`.
    struct queue_data {
        /// The number of reserved slots, including tasks awaiting callback invocation.
        std::size_t active_{0};
        /// The head of the list of tasks awaiting a slot, or `nullptr` if empty.
        task_base* pending_{nullptr};
    };

    /// The number of execution slots.
    const std::size_t capacity_{0};

    /// The queue state. All checks and changes to reservations and waiters occur under the same lock.
    synchronized_value<queue_data> data_{::std::in_place};

    /// Returns whether `data` has fewer than `capacity_` reservations.
    [[nodiscard]] bool can_admit(const queue_data& data) const noexcept { return data.active_ < capacity_; }

    /// Reserves one slot in `data`.
    ///
    /// - Requires: `can_admit(data)`.
    static void admit(queue_data& data) noexcept { ++data.active_; }

    /// Queues `task` in `data` without reserving a slot.
    ///
    /// - Requires: `task` belongs to no intrusive list.
    static void add_pending(task_base* task, queue_data& data) noexcept { push(data.pending_, task); }

    /// Prepends `task` to the list headed by `head`.
    ///
    /// - Requires: `task` belongs to no intrusive list.
    static void push(task_base*& head, task_base* task) noexcept {
        task->next_ = head;
        head        = task;
    }

    /// Removes and returns the first task, clearing its `next_` link.
    ///
    /// - Requires: `head != nullptr`.
    static task_base* pop(task_base*& head) noexcept {
        task_base* result = head;
        head              = result->next_;
        result->next_     = nullptr;
        return result;
    }
};

} // namespace beman::gates::detail

#endif
