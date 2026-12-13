// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

#ifndef BEMAN_GATES_DETAIL_RW_TASK_QUEUE_HPP
#define BEMAN_GATES_DETAIL_RW_TASK_QUEUE_HPP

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
    #include <atomic>
    #include <cstddef>
    #include <exception>
#endif

namespace beman::gates::detail {

/// A simple, low-level reader/writer task queue.
///
/// Shared tasks can execute concurrently. Exclusive tasks execute one at a time and exclude shared tasks. The queue
/// gives preference to exclusive tasks: once an exclusive task is waiting, newly enqueued shared tasks wait as well.
///
/// - Requires: all tasks accepted by `enqueue()` or `try_enqueue()` need to be completed (and `release()` called)
///   before the queue is destroyed.
/// - Note: the order of execution of tasks is not guaranteed.
struct rw_task_queue {
    /// The access mode requested by a task.
    enum class access { exclusive, shared };

    rw_task_queue() = default;
    ~rw_task_queue() {
        data_.apply([&](queue_data& data) noexcept {
            if (data.active_readers_ != 0 || data.active_writer_ || data.waiting_readers_count_ != 0 ||
                data.waiting_writers_count_ != 0) {
                std::terminate();
            }
        });
    }

    rw_task_queue(const rw_task_queue&)            = delete;
    rw_task_queue& operator=(const rw_task_queue&) = delete;

    /// Adds `t` to the execution queue with the requested access mode.
    ///
    /// A shared task starts immediately if no exclusive task has a reservation or is waiting. An exclusive task
    /// starts immediately when the queue is idle and has no pending tasks. Otherwise, this queues `t` for a later
    /// `release()`.
    ///
    /// - Requires: `t` is not in the queue already.
    /// - Requires: `t` remains alive until its execution callback is invoked.
    /// - Requires: `release()` is called exactly once with the requested access mode after the task completes.
    /// - Note: The queue uses `t->next_` to link pending tasks. The caller must leave that link alone while the task
    ///   is pending.
    void enqueue(task_base* t, access requested_access) noexcept {
        bool admitted = false;
        data_.apply([&](queue_data& data) noexcept {
            if (can_admit(requested_access, data)) {
                admit(requested_access, data);
                admitted = true;
            } else {
                add_pending(t, requested_access, data);
            }
        });
        if (admitted) {
            t->execute_(t);
        }
    }

    /// Attempts to reserve the queue for `t` and start it immediately.
    ///
    /// A shared task succeeds when no exclusive task has a reservation or is waiting. An exclusive task succeeds
    /// only when the queue is idle. Otherwise, this returns `false` without starting `t`.
    ///
    /// - Requires: `t` is not in the queue already.
    /// - Requires: if `t` is started, `t` remains alive until its execution callback is invoked.
    /// - Requires: if `t` is started, `release()` is called exactly once with the requested access mode after the
    ///   task completes.
    [[nodiscard]] bool try_enqueue(task_base* t, access requested_access) noexcept {
        bool admitted = false;
        data_.apply([&](queue_data& data) noexcept {
            admitted = can_admit(requested_access, data);
            if (admitted) {
                admit(requested_access, data);
            }
        });

        if (admitted) {
            t->execute_(t);
        }
        return admitted;
    }

    /// Releases the completed task's slot. Returns a detached list of newly reserved tasks, or `nullptr` if none.
    ///
    /// If no other reservations remain, reserves one waiting exclusive task if available, or all waiting shared
    /// tasks. The caller must start every returned task.
    ///
    /// - Requires: a task with a reservation for `completed_access` has completed.
    [[nodiscard]] task_base* release(access completed_access) noexcept {
        task_base* ready = nullptr;
        data_.apply([&](queue_data& data) noexcept {
            if (completed_access == access::shared) {
                --data.active_readers_;
            } else {
                data.active_writer_ = false;
            }

            if (!data.active_writer_ && data.active_readers_ == 0) {
                if (data.waiting_writers_count_ != 0) {
                    ready = pop(data.waiting_writers_);
                    --data.waiting_writers_count_;
                    data.active_writer_ = true;
                } else if (data.waiting_readers_count_ != 0) {
                    ready                       = data.waiting_readers_;
                    data.waiting_readers_       = nullptr;
                    data.active_readers_        = data.waiting_readers_count_;
                    data.waiting_readers_count_ = 0;
                }
            }
        });
        return ready;
    }

  private:
    /// The queue state.
    struct queue_data {
        /// Number of currently active shared tasks.
        std::size_t active_readers_{0};
        /// Whether an exclusive task is currently active.
        bool active_writer_{false};
        /// Pending shared-access tasks.
        task_base* waiting_readers_{nullptr};
        /// Pending exclusive-access tasks.
        task_base* waiting_writers_{nullptr};
        /// Number of pending shared-access tasks.
        std::size_t waiting_readers_count_{0};
        /// Number of pending exclusive-access tasks.
        std::size_t waiting_writers_count_{0};
    };

    /// The synchronized queue state.
    synchronized_value<queue_data> data_{::std::in_place};

    /// Returns whether the request can be admitted immediately under the writer-preference policy in `data`.
    [[nodiscard]] static bool can_admit(access requested_access, const queue_data& data) noexcept {
        if (requested_access == access::shared) {
            return !data.active_writer_ && data.waiting_writers_count_ == 0;
        }
        return !data.active_writer_ && data.active_readers_ == 0 && data.waiting_readers_count_ == 0 &&
               data.waiting_writers_count_ == 0;
    }

    /// Performs GATE-ADMIT for an immediate acquisition by reserving access in `data`.
    static void admit(access requested_access, queue_data& data) noexcept {
        if (requested_access == access::shared) {
            ++data.active_readers_;
        } else {
            data.active_writer_ = true;
        }
    }

    /// Adds a task to the pending list in `data` for `requested_access`.
    static void add_pending(task_base* task, access requested_access, queue_data& data) noexcept {
        if (requested_access == access::shared) {
            push(data.waiting_readers_, task);
            ++data.waiting_readers_count_;
        } else {
            push(data.waiting_writers_, task);
            ++data.waiting_writers_count_;
        }
    }

    /// Adds `task` to the head of an intrusive pending list.
    static void push(task_base*& head, task_base* task) noexcept {
        task->next_ = head;
        head        = task;
    }

    /// Removes and returns the head of an intrusive pending list.
    static task_base* pop(task_base*& head) noexcept {
        task_base* result = head;
        head              = result->next_;
        result->next_     = nullptr;
        return result;
    }
};

} // namespace beman::gates::detail

#endif
