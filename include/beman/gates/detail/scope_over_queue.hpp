// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

#ifndef BEMAN_GATES_DETAIL_SCOPE_OVER_QUEUE_HPP
#define BEMAN_GATES_DETAIL_SCOPE_OVER_QUEUE_HPP

#include <beman/gates/config.hpp>

#if BEMAN_GATES_USE_MODULES() && !defined(BEMAN_GATES_INCLUDED_FROM_INTERFACE_UNIT)
import beman.gates;
import beman.execution;
#else
    #include <beman/gates/busy_error.hpp>
    #include <beman/gates/detail/profiling.hpp>
    #include <beman/gates/detail/task_base.hpp>
    #include <beman/gates/detail/generic_sender.hpp>

    #include <beman/execution/execution.hpp>
#endif

#ifndef BEMAN_HAS_IMPORT_STD
    #include <type_traits>
#endif

namespace beman::gates::detail {

/// A collection of pending callbacks for one queue that need to be drained on one thread.
template <typename Queue>
struct queue_drain {
    /// Dispatches the enter completions in `admitted` and the exit callback `completion` for `queue`.
    ///
    /// Invokes each enter callback once in list order, then invokes `completion` once after those callbacks return.
    /// All invocations occur on the calling thread.
    ///
    /// If `admitted` is null, invokes `completion` before returning. During that callback, any drain for `queue`
    /// that was active on entry is unavailable for deferral.
    ///
    /// When `admitted` is non-null, this call may return before invoking the supplied callbacks.
    ///
    /// - Requires: `admitted` is null or points to a finite, null-terminated list.
    /// - Requires: `completion` points to a node outside `admitted`, and `completion->next_` is null.
    /// - Requires: None of the supplied nodes is already pending in a drain. Each node has a valid callback
    ///   and remains alive until its callback begins. The drain has exclusive use of `next_` until then.
    static void complete(Queue* queue, task_base* admitted, task_base* completion) noexcept {
        if (!admitted) {
            complete_inline(queue, completion);
        } else if (!try_defer(queue, admitted, completion)) {
            queue_drain{queue, admitted, completion}.drain();
        }
    }

  private:
    queue_drain(Queue* queue, task_base* admitted, task_base* completion) noexcept
        : queue_{queue}, admitted_{admitted}, completions_{completion} {}

    /// Invokes the callback in `completion`, temporarily disabling deferral to the active drain if that drain belongs
    /// to `queue`.
    ///
    /// - Requires: `completion` points to a live node with a valid `execute_` callback.
    static void complete_inline(Queue* queue, task_base* completion) noexcept {
        BEMAN_GATES_PROFILE_SCOPE_NAMED("queue_drain::complete_inline");
        auto* previous = active_;
        if (previous && previous->queue_ == queue) {
            // The callback may wait for work that would otherwise be deferred to this drain.
            active_ = nullptr;
        }
        completion->execute_(completion);
        active_ = previous;
    }

    /// If the active drain is for `queue` and has no enter completions pending, transfers the list `admitted`
    /// and exit callback `completion` to it and returns `true`. Otherwise, the caller retains both inputs and
    /// this returns `false`.
    ///
    /// - Requires: `admitted` and `completion` satisfy the node requirements of `complete()`.
    [[nodiscard]] static bool try_defer(Queue* queue, task_base* admitted, task_base* completion) noexcept {
        auto* drain = active_;
        if (!drain || drain->queue_ != queue || drain->admitted_) {
            return false;
        }
        BEMAN_GATES_PROFILE_SCOPE_NAMED("queue_drain::try_defer");

        drain->admitted_    = admitted;
        completion->next_   = drain->completions_;
        drain->completions_ = completion;
        return true;
    }

    /// Delivers enter completions for admitted requests and then delivers pending exit completions.
    ///
    /// Makes this the active drain while invoking enter callbacks, including those deferred to it. Once no enter
    /// completions remain, restores the previous active drain and invokes the pending exit callbacks.
    void drain() noexcept {
        BEMAN_GATES_PROFILE_SCOPE_NAMED("queue_drain::drain");
        auto* previous = active_;
        active_        = this;
        while (auto* task = admitted_) {
            BEMAN_GATES_PROFILE_SCOPE_NAMED("queue_drain::deliver new admission");
            admitted_   = task->next_;
            task->next_ = nullptr;
            task->execute_(task);
        }
        active_ = previous;

        // Invoking completions in reverse order of deferral preserves the order in which
        // they ran as the old recursive calls returned.
        while (auto* done = completions_) {
            BEMAN_GATES_PROFILE_SCOPE_NAMED("queue_drain::deliver exit completion");
            completions_ = done->next_;
            done->execute_(done); // May destroy its own operation state.
        }
    }

    /// The currently active drain for the thread, if any.
    inline static thread_local queue_drain* active_ = nullptr;
    /// The queue from which we drain tasks.
    Queue* queue_;
    /// Admitted requests whose enter completions are pending.
    task_base* admitted_;
    /// Deferred exit completions to be delivered after the enter completions.
    task_base* completions_;
};

/// Operation state completing the execution of a task in the task queue described by `QueueTraits`.
template <typename QueueTraits, ::beman::execution::receiver Receiver>
struct complete_state : private task_base {
    /// This is an operation state.
    using operation_state_concept = ::beman::execution::operation_state_tag;

    /// Constructs `*this` from `r` and `q`.
    complete_state(Receiver&& r, typename QueueTraits::queue_type* q)
        : receiver_{std::forward<Receiver>(r)}, queue_{q} {}

    /// Start the operation of completing executing in the task queue.
    void start() & noexcept {
        BEMAN_GATES_PROFILE_SCOPE_NAMED("op_complete::start");
        this->execute_ = [](task_base* self) noexcept {
            ::beman::execution::set_value(std::move(static_cast<complete_state*>(self)->receiver_));
        };
        // GATE-RELEASE and any successor admissions (GATE-ADMIT) share one handoff.
        auto* admitted = QueueTraits::release_and_admit(queue_);
        queue_drain<typename QueueTraits::queue_type>::complete(queue_, admitted, this);
    }

  private:
    /// The receiver that will be notified when the scope is exited.
    std::remove_cvref_t<Receiver> receiver_;
    /// The queue in which we need to complete executing.
    typename QueueTraits::queue_type* queue_;
};

/// Helper used to create a complete sender for the task queue described by `QueueTraits`.
template <typename QueueTraits>
struct complete_sender_for {
    /// The operation state type resulting from connecting to `Receiver`.
    template <::beman::execution::receiver Receiver>
    using state = complete_state<QueueTraits, Receiver>;

    /// The type of the complete sender for the task queue described by `QueueTraits`.
    using type = generic_sender<typename QueueTraits::queue_type*,
                                ::beman::execution::completion_signatures<::beman::execution::set_value_t()>,
                                state>;
};

/// The type of the complete sender for the task queue described by `QueueTraits`.
template <typename QueueTraits>
using complete_sender_t = typename complete_sender_for<QueueTraits>::type;

template <typename QueueTraits, ::beman::execution::receiver Receiver>
struct start_state : task_base {
    /// This is an operation state.
    using operation_state_concept = ::beman::execution::operation_state_tag;

    /// Constructs `*this` from `r` and `q`.
    start_state(Receiver&& r, typename QueueTraits::queue_type* q)
        : task_base{&complete_acquire}, receiver_{std::forward<Receiver>(r)}, queue_{q} {}

    /// Starts the enter operation by submitting an acquisition request.
    void start() & noexcept {
        BEMAN_GATES_PROFILE_SCOPE_NAMED("op_start::start");
        // The trait performs GATE-ACQUIRE. For GATE-AFTER-ACQUIRE, the queue handles
        // immediate admission and this operation handles speculative failure.
        if constexpr (QueueTraits::speculative) {
            if (!QueueTraits::try_acquire(queue_, this)) {
                ::beman::execution::set_error(std::move(receiver_), beman::gates::busy_error{});
            }
        } else {
            QueueTraits::acquire(queue_, this);
        }
    }

  private:
    /// The receiver that will be notified when the scope is entered.
    std::remove_cvref_t<Receiver> receiver_;
    /// The queue in which we need to start executing.
    QueueTraits::queue_type* queue_;

    /// GATE-AFTER-ADMIT for one request. Completes the enter operation with its exit sender.
    static void complete_acquire(task_base* self) noexcept {
        BEMAN_GATES_PROFILE_SCOPE_NAMED("op_start::accept");
        auto* s = static_cast<start_state<QueueTraits, Receiver>*>(self);
        ::beman::execution::set_value(std::move(s->receiver_), complete_sender_t<QueueTraits>(s->queue_));
    }
};

template <typename QueueTraits>
struct start_sender_for {
    /// The operation state type resulting from connecting to `Receiver`.
    template <::beman::execution::receiver Receiver>
    using state = start_state<QueueTraits, Receiver>;

    /// Only speculative requests can fail with busy_error.
    using success    = ::beman::execution::set_value_t(complete_sender_t<QueueTraits>);
    using signatures = std::conditional_t<
        QueueTraits::speculative,
        ::beman::execution::completion_signatures<success, ::beman::execution::set_error_t(busy_error)>,
        ::beman::execution::completion_signatures<success>>;

    /// The type of the start sender for the task queue described by `QueueTraits`.
    using type = generic_sender<typename QueueTraits::queue_type*, signatures, state>;
};

/// The type of the start sender for the task queue described by `QueueTraits`.
template <typename QueueTraits>
using start_sender_t = typename start_sender_for<QueueTraits>::type;

/// Returns an enter-scope sender that wraps `q`, using `QueueTraits` for interacting with it.
template <typename QueueTraits>
inline ::beman::execution::enter_scope_sender auto scope_over_queue(typename QueueTraits::queue_type* q) noexcept {
    using sender_t = start_sender_t<QueueTraits>;
    static_assert(::beman::execution::enter_scope_sender_in<sender_t, ::beman::execution::env<>>);
    return sender_t{q};
}

} // namespace beman::gates::detail

#endif
