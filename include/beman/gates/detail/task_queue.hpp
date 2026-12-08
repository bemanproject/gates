// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

#ifndef BEMAN_GATES_DETAIL_TASK_QUEUE_HPP
#define BEMAN_GATES_DETAIL_TASK_QUEUE_HPP

#include <beman/gates/config.hpp>

#if BEMAN_GATES_USE_MODULES() && !defined(BEMAN_GATES_INCLUDED_FROM_INTERFACE_UNIT)
import beman.gates;
#else
    #include <beman/gates/detail/task_base.hpp>
#endif

#ifdef BEMAN_HAS_IMPORT_STD
import std;
#else
    #include <atomic>
    #include <cstddef>
    #include <exception>
#endif

namespace beman::gates::detail {

/// A simple, low-level task queue.
///
/// - Requires: all tasks accepted by `enqueue()` or `try_enqueue()` need to be completed (and `release()` called)
///   before the queue is destroyed.
/// - Note: the order of execution of tasks is not guaranteed.
struct task_queue {

    task_queue() = default;
    ~task_queue() {
        if (count_.load(::std::memory_order_acquire) > 0) {
            std::terminate();
        }
    }

    /// Adds `t` to the execution queue.
    ///
    /// Acquiring an empty queue also admits a task (GATE-ADMIT) and invokes its callback. Otherwise, the task waits
    /// for a later release.
    ///
    /// - Requires: `t` is not in the queue already.
    /// - Requires: `t` remains alive until its execution callback is invoked.
    /// - Requires: `release()` is called exactly once after the task completes.
    /// - Note: The queue uses `t->next_` to link pending tasks. The caller must leave that link alone while the task
    ///   is pending.
    void enqueue(task_base* t) {
        t->next_ = head_.load(std::memory_order_relaxed);
        while (!head_.compare_exchange_weak(t->next_, t, std::memory_order_release, std::memory_order_relaxed)) {
        }

        if (count_.fetch_add(1, std::memory_order_acq_rel) == 0) {
            start_next_task();
        }
    }

    /// Attempts to reserve the queue for `t` and start it immediately.
    ///
    /// Returns `true` if the queue was idle and `t` was started; otherwise returns `false` without starting `t`.
    ///
    /// - Requires: `t` is not in the queue already.
    /// - Requires: if `t` is started, `t` remains alive until its execution callback is invoked.
    /// - Requires: if `t` is started, `release()` is called exactly once after the task completes.
    bool try_enqueue(task_base* t) {
        size_t expected = 0;
        if (!count_.compare_exchange_strong(expected, 1, std::memory_order_acq_rel)) {
            return false;
        }
        t->execute_(t);
        return true;
    }

    /// Performs GATE-RELEASE and, if a successor is available, GATE-ADMIT.
    /// Returns the admitted task with its slot already reserved, or nullptr. The caller must invoke its callback.
    ///
    /// - Requires: the task occupying the slot has completed.
    [[nodiscard]] task_base* release() noexcept {
        if (count_.fetch_sub(1, ::std::memory_order_acq_rel) > 1) {
            return pop_next_task();
        }
        return nullptr;
    }

  private:
    /// Pops the next task from the queue; returns `nullptr` if the queue is empty.
    task_base* pop() noexcept {
        auto* old = head_.load(std::memory_order_acquire);
        while (old != nullptr) {
            auto* next = old->next_;
            if (head_.compare_exchange_weak(old, next, std::memory_order_acquire, std::memory_order_acquire)) {
                old->next_ = nullptr;
                return old;
            }
        }
        return nullptr;
    }

    /// Starts executing the next task in the queue.
    void start_next_task() {
        auto* next = pop_next_task();
        next->execute_(next);
    }

    /// Removes the next task when the scheduling counter guarantees one is available.
    task_base* pop_next_task() noexcept {
        task_base* next;
        while ((next = pop()) == nullptr) {
            // Should never happen.
            // `count_` says a task exists, but we increment `count_` after we enqueue the task.
        }
        return next;
    }

  private:
    /// Scheduling counter for outstanding tasks; includes the task currently executing.
    /// This is incremented after publishing a task to `head_`, so it can be transiently
    /// lower than the number of visible queued/running tasks.
    std::atomic<size_t> count_{0};
    /// The head of the queue of tasks that are waiting to be executed.
    std::atomic<task_base*> head_{nullptr};
};

} // namespace beman::gates::detail

#endif
