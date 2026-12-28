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
        if (head_.load(std::memory_order_acquire) != &idle_) {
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
    /// - Note: The queue owns the intrusive link until dispatch.
    void enqueue(task_base* t) noexcept {
        auto* observed = head_.load(std::memory_order_relaxed);
        for (;;) {
            // A producer can pause until the observed node has been deallocated.
            // We require address-based copying and comparison of stale pointers.
            // Never dereference observed here. If its address is reused, a successful
            // push must link to the current node at that address.
            const bool start_inline = observed == &idle_;
            t->next_                = start_inline ? nullptr : observed;
            auto* desired           = start_inline ? nullptr : t;
            if (head_.compare_exchange_weak(observed, desired, std::memory_order_acq_rel, std::memory_order_relaxed)) {
                // A queued task may already have run and destroyed itself.
                if (start_inline) {
                    t->execute_(t);
                }
                return;
            }
        }
    }

    /// Attempts to reserve the queue for `t` and start it immediately.
    ///
    /// Returns `true` if the queue was idle and `t` was started; otherwise returns `false` without starting `t`.
    ///
    /// - Requires: `t` is not in the queue already.
    /// - Requires: if `t` is started, `t` remains alive until its execution callback is invoked.
    /// - Requires: if `t` is started, `release()` is called exactly once after the task completes.
    bool try_enqueue(task_base* t) noexcept {
        auto* expected = &idle_;
        if (!head_.compare_exchange_strong(expected, nullptr, std::memory_order_acq_rel, std::memory_order_relaxed)) {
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
        // Only the reservation holder can pop. Concurrent pushes can cover a waiter,
        // but cannot remove it or change its link. Acquire before reading each new head.
        auto* waiter = head_.load(std::memory_order_acquire);
        for (;;) {
            auto* desired = waiter ? waiter->next_ : &idle_;
            if (head_.compare_exchange_weak(waiter, desired, std::memory_order_acq_rel, std::memory_order_acquire)) {
                if (waiter) {
                    waiter->next_ = nullptr;
                }
                return waiter;
            }
        }
    }

  private:
    /// Only the marker's address is used. Null means reserved with no waiters.
    /// Any other pointer identifies the newest waiter, never the running task.
    inline static task_base idle_{};

    /// Each successful CAS publishes prior writes and acquires the previous update.
    /// In particular, a new idle acquisition observes the preceding holder's release.
    std::atomic<task_base*> head_{&idle_};
};

} // namespace beman::gates::detail

#endif
