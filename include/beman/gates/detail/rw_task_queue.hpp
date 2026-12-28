// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

#ifndef BEMAN_GATES_DETAIL_RW_TASK_QUEUE_HPP
#define BEMAN_GATES_DETAIL_RW_TASK_QUEUE_HPP

#include <beman/gates/config.hpp>

#if BEMAN_GATES_USE_MODULES() && !defined(BEMAN_GATES_INCLUDED_FROM_INTERFACE_UNIT)
import beman.gates;
#else
    #include <beman/gates/detail/intrusive_task_list.hpp>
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
    enum class access {
        /// The task holds the only reservation until it releases the queue.
        exclusive,
        /// The task may hold a reservation alongside other shared tasks.
        shared
    };

    rw_task_queue() = default;
    ~rw_task_queue() {
        data_.apply([&](queue_data& data) noexcept {
            if (data.active_readers_ != 0 || data.active_writer_ || !data.waiting_readers_.empty() ||
                !data.waiting_writers_.empty()) {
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
    /// - Requires: `t` points to a task with a valid callback and belongs to no intrusive list.
    /// - Requires: `t` remains alive until its callback begins.
    /// - Requires: The caller leaves `t->next_` untouched while `t` is queued.
    /// - Requires: `release()` is called exactly once with the requested access mode after the task completes.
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
    /// - Requires: `t` points to a task with a valid callback and belongs to no intrusive list.
    /// - Requires: If admitted, `t` remains alive until its callback begins.
    /// - Requires: If admitted, `release()` is called exactly once with the requested access mode after the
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

    /// Releases the completed task's reservation and returns the head of a list of newly admitted tasks, or
    /// `nullptr` if none.
    ///
    /// If no other reservations remain, reserves one waiting exclusive task if available, or all waiting shared
    /// tasks. Each returned task holds its reservation before its callback begins.
    ///
    /// The caller must invoke each returned task's callback exactly once. Before invoking `task->execute_(task)`,
    /// save `task->next_` and clear it. The callback may destroy `task`.
    ///
    /// - Requires: A completed task still holds a reservation for `completed_access`.
    [[nodiscard]] task_base* release(access completed_access) noexcept {
        task_base* ready = nullptr;
        data_.apply([&](queue_data& data) noexcept {
            if (completed_access == access::shared) {
                --data.active_readers_;
            } else {
                data.active_writer_ = false;
            }

            if (!data.active_writer_ && data.active_readers_ == 0) {
                if (!data.waiting_writers_.empty()) {
                    ready               = data.waiting_writers_.pop_front();
                    data.active_writer_ = true;
                } else if (!data.waiting_readers_.empty()) {
                    ready                       = data.waiting_readers_.take_all();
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
        intrusive_task_list waiting_readers_;
        /// Pending exclusive-access tasks.
        intrusive_task_list waiting_writers_;
        /// Number of pending shared-access tasks.
        std::size_t waiting_readers_count_{0};
    };

    /// The synchronized queue state.
    synchronized_value<queue_data> data_{::std::in_place};

    /// Returns whether the request can be admitted immediately under the writer-preference policy in `data`.
    [[nodiscard]] static bool can_admit(access requested_access, const queue_data& data) noexcept {
        if (requested_access == access::shared) {
            return !data.active_writer_ && data.waiting_writers_.empty();
        }
        return !data.active_writer_ && data.active_readers_ == 0 && data.waiting_readers_.empty() &&
               data.waiting_writers_.empty();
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
            data.waiting_readers_.push_front(task);
            ++data.waiting_readers_count_;
        } else {
            data.waiting_writers_.push_front(task);
        }
    }
};

} // namespace beman::gates::detail

#endif
