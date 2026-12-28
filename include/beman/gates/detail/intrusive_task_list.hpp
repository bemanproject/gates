// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

#ifndef BEMAN_GATES_DETAIL_INTRUSIVE_TASK_LIST_HPP
#define BEMAN_GATES_DETAIL_INTRUSIVE_TASK_LIST_HPP

#include <beman/gates/config.hpp>

#if BEMAN_GATES_USE_MODULES() && !defined(BEMAN_GATES_INCLUDED_FROM_INTERFACE_UNIT)
import beman.gates;
#else
    #include <beman/gates/detail/task_base.hpp>

namespace beman::gates::detail {

/// A non-owning list of tasks linked through `task_base::next_`.
///
/// The caller synchronizes access and keeps each task alive while it belongs to the list.
/// The list has exclusive use of each linked task's `next_` pointer.
struct intrusive_task_list {
    intrusive_task_list()                                      = default;
    intrusive_task_list(const intrusive_task_list&)            = delete;
    intrusive_task_list& operator=(const intrusive_task_list&) = delete;

    /// Returns whether the list contains no tasks.
    [[nodiscard]] bool empty() const noexcept { return head_ == nullptr; }

    /// Prepends `task` to the list.
    ///
    /// - Requires: `task` points to a task that belongs to no intrusive list.
    void push_front(task_base* task) noexcept {
        task->next_ = head_;
        head_       = task;
    }

    /// Removes and returns the first task, or returns `nullptr` if empty.
    ///
    /// - Postcondition: The returned task, if any, has `next_ == nullptr`.
    [[nodiscard]] task_base* pop_front() noexcept {
        auto* task = head_;
        if (task != nullptr) {
            head_       = task->next_;
            task->next_ = nullptr;
        }
        return task;
    }

    /// Empties the list and returns the head of the intact chain, or `nullptr` if empty.
    [[nodiscard]] task_base* take_all() noexcept {
        auto* tasks = head_;
        head_       = nullptr;
        return tasks;
    }

  private:
    /// The first task, or `nullptr` if the list is empty.
    task_base* head_{nullptr};
};

} // namespace beman::gates::detail

#endif

#endif
