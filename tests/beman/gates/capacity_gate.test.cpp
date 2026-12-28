// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

#include <beman/gates/capacity_gate.hpp>
#include <beman/execution/execution.hpp>

#include "completion_call_depth.hpp"
#include "gate_signatures.hpp"

#include <gtest/gtest.h>

#include <array>
#include <atomic>
#include <chrono>
#include <concepts>
#include <cstddef>
#include <limits>
#include <semaphore>
#include <thread>
#include <type_traits>
#include <utility>

namespace ex = beman::execution;
using namespace beman::gates;
using beman::gates::tests::acquisition;
using beman::gates::tests::check_signatures;
using beman::gates::tests::completion_call_depth;
using beman::gates::tests::measure_completion_call_depth;

/// Both entry modes provide an exit sender, and only speculative entry can report a busy gate.
TEST(CapacityGateTest, ScopeSignatures) {
    check_signatures<decltype(std::declval<capacity_gate&>().acquire()), acquisition::ordinary>();
    check_signatures<decltype(std::declval<capacity_gate&>().try_acquire()), acquisition::speculative>();
}

/// The gate has a fixed address and requires an explicit capacity.
TEST(CapacityGateTest, ConstructionAndAcquisition) {
    static_assert(std::is_nothrow_constructible_v<capacity_gate, std::size_t>);
    static_assert(std::is_nothrow_destructible_v<capacity_gate>);
    static_assert(!std::default_initializable<capacity_gate>);
    static_assert(!std::copy_constructible<capacity_gate>);
    static_assert(!std::move_constructible<capacity_gate>);
    static_assert(noexcept(std::declval<capacity_gate&>().acquire()));
    static_assert(noexcept(std::declval<capacity_gate&>().try_acquire()));
}

/// The maximum capacity is a constant expression covering the full range of `std::size_t`.
TEST(CapacityGateTest, MaxCapacity) {
    static_assert(std::same_as<decltype(capacity_gate::max()), std::size_t>);
    static_assert(noexcept(capacity_gate::max()));
    static_assert(capacity_gate::max() == (std::numeric_limits<std::size_t>::max)());
}

/// A gate constructed at the supported limit can admit work.
TEST(CapacityGateTest, CanAcquireAtMaxCapacity) {

    // Arrange
    capacity_gate sut{capacity_gate::max()};

    // Act
    const auto result = ex::sync_wait(ex::within(sut.try_acquire(), ex::just()));

    // Assert
    EXPECT_TRUE(result.has_value());
}

/// Zero capacity provides one reusable slot.
TEST(CapacityGateTest, ZeroCapacityProvidesOneSlot) {

    // Arrange
    capacity_gate      sut{0};
    ex::counting_scope scope;
    ex::run_loop       holder;
    bool               busy    = false;
    auto               attempt = [&](auto work) {
        ex::spawn(ex::within(sut.try_acquire(), std::move(work)) |
                      ex::upon_error([&](const busy_error&) noexcept { busy = true; }),
                  scope.get_token());
        return !std::exchange(busy, false);
    };

    // Act
    const bool first_admitted  = attempt(ex::schedule(holder.get_scheduler()));
    const bool second_admitted = attempt(ex::just());
    holder.finish();
    holder.run();
    const bool retry_admitted = attempt(ex::just());
    ex::sync_wait(scope.join());

    // Assert
    EXPECT_TRUE(first_admitted);
    EXPECT_FALSE(second_admitted);
    EXPECT_TRUE(retry_admitted);
}

/// A speculative scope can use the last free slot and returns it on exit.
TEST(CapacityGateTest, TryAcquireReportsBusyOnlyWhenFull) {

    // Arrange
    capacity_gate      sut{2};
    ex::counting_scope scope;
    ex::run_loop       first;
    ex::run_loop       second;
    const auto         token           = scope.get_token();
    bool               second_rejected = false;
    bool               busy            = false;
    int                executions      = 0;

    // Act
    ex::spawn(ex::within(sut.acquire(), ex::schedule(first.get_scheduler())), token);
    ex::spawn(ex::within(sut.try_acquire(), ex::schedule(second.get_scheduler())) |
                  ex::upon_error([&](const busy_error&) noexcept { second_rejected = true; }),
              token);
    auto work = ex::just() | ex::then([&]() noexcept { ++executions; });
    ex::spawn(ex::within(sut.try_acquire(), work) | ex::upon_error([&](const busy_error&) noexcept { busy = true; }),
              token);
    const bool rejected_while_full = busy && executions == 0;
    second.finish();
    second.run();
    const bool retry_succeeded = ex::sync_wait(ex::within(sut.try_acquire(), work)).has_value();
    first.finish();
    first.run();
    ex::sync_wait(scope.join());

    // Assert
    EXPECT_FALSE(second_rejected);
    EXPECT_TRUE(rejected_while_full);
    EXPECT_TRUE(retry_succeeded);
    EXPECT_EQ(executions, 1);
}

/// Releasing one of two occupied slots admits one waiter while the other holder remains active.
TEST(CapacityGateTest, EachExitAdmitsOneWaitingScope) {

    // Arrange
    capacity_gate      sut{2};
    ex::counting_scope scope;
    ex::run_loop       first;
    ex::run_loop       second;
    ex::run_loop       waiters;
    const auto         token   = scope.get_token();
    int                started = 0;
    auto               work    = ex::just() | ex::then([&]() noexcept { ++started; }) |
                                 ex::let_value([&]() noexcept { return ex::schedule(waiters.get_scheduler()); });

    // Act
    ex::spawn(ex::within(sut.acquire(), ex::schedule(first.get_scheduler())), token);
    ex::spawn(ex::within(sut.acquire(), ex::schedule(second.get_scheduler())), token);
    ex::spawn(ex::within(sut.acquire(), work), token);
    ex::spawn(ex::within(sut.acquire(), work), token);
    const int before_exit = started;
    first.finish();
    first.run();
    const int after_first_exit = started;
    second.finish();
    second.run();
    const int after_second_exit = started;
    waiters.finish();
    waiters.run();
    ex::sync_wait(scope.join());

    // Assert
    EXPECT_EQ(before_exit, 0);
    EXPECT_EQ(after_first_exit, 1);
    EXPECT_EQ(after_second_exit, 2);
}

/// Concurrent callers can fill both slots, but a third body must wait for an exit.
TEST(CapacityGateTest, ConcurrentWorkRespectsCapacity) {

    // Arrange
    constexpr int              capacity = 2;
    capacity_gate              sut{capacity};
    std::array<std::thread, 4> workers;
    std::counting_semaphore<>  started{0};
    std::counting_semaphore<>  finish{0};
    std::atomic<int>           active{0};
    std::atomic<int>           completed{0};
    std::atomic<bool>          exceeded_capacity{false};

    // Act
    for (auto& worker : workers) {
        worker = std::thread{[&] {
            auto work = ex::just() | ex::then([&]() noexcept {
                            if (++active > capacity) {
                                exceeded_capacity = true;
                            }
                            started.release();
                            finish.acquire();
                            --active;
                            ++completed;
                        });
            ex::sync_wait(ex::within(sut.acquire(), std::move(work)));
        }};
    }
    const bool filled =
        started.try_acquire_for(std::chrono::seconds{5}) && started.try_acquire_for(std::chrono::seconds{5});
    const int simultaneous = active.load();
    finish.release(workers.size());
    for (auto& worker : workers) {
        worker.join();
    }

    // Assert
    EXPECT_TRUE(filled);
    EXPECT_EQ(simultaneous, capacity);
    EXPECT_FALSE(exceeded_capacity.load());
    EXPECT_EQ(completed.load(), workers.size());
}

/// A long chain of immediately completing waiters reuses one slot without nesting their completions.
TEST(CapacityGateTest, QueuedWorkCompletesWithBoundedStackDepth) {

    // Arrange
    constexpr int         waiter_count = 512;
    capacity_gate         sut{1};
    ex::counting_scope    scope;
    ex::run_loop          holder;
    completion_call_depth depth;
    const auto            token     = scope.get_token();
    int                   completed = 0;

    // Act
    ex::spawn(ex::within(sut.acquire(), ex::schedule(holder.get_scheduler())), token);
    for (int i = 0; i < waiter_count; ++i) {
        auto work = measure_completion_call_depth(depth) | ex::then([&]() noexcept { ++completed; });
        ex::spawn(ex::within(sut.acquire(), std::move(work)), token);
    }
    holder.finish();
    holder.run();
    ex::sync_wait(scope.join());

    // Assert
    EXPECT_EQ(completed, waiter_count);
    EXPECT_EQ(depth.maximum, 1);
}

/// An exit callback can start and finish another scope inline, even when it queues a successor.
TEST(CapacityGateTest, WorkStartedByWaiterExitCallbackCompletesInline) {

    // Arrange
    capacity_gate      sut{1};
    ex::counting_scope scope;
    ex::run_loop       holder;
    const auto         token               = scope.get_token();
    bool               reentrant_completed = false;
    bool               completed_inline    = false;

    // Act
    auto enqueue_waiter =
        ex::just() | ex::then([&]() noexcept { ex::spawn(ex::within(sut.acquire(), ex::just()), token); });
    auto reentrant = ex::within(sut.acquire(), std::move(enqueue_waiter)) |
                     ex::then([&]() noexcept { reentrant_completed = true; });
    auto on_exit   = ex::then([&]() noexcept {
        ex::spawn(std::move(reentrant), token);
        completed_inline = reentrant_completed;
    });
    ex::spawn(ex::within(sut.acquire(), ex::schedule(holder.get_scheduler())), token);
    ex::spawn(ex::within(sut.acquire(), ex::just()) | std::move(on_exit), token);
    holder.finish();
    holder.run();
    ex::sync_wait(scope.join());

    // Assert
    EXPECT_TRUE(completed_inline);
}

/// A queued body without a scheduler starts on the thread that releases its slot.
TEST(CapacityGateTest, QueuedWorkStartsOnTheReleasingThread) {

    // Arrange
    capacity_gate      sut{2};
    ex::counting_scope scope;
    ex::run_loop       first;
    ex::run_loop       second;
    const auto         token = scope.get_token();
    std::thread::id    successor_thread;
    auto               work = ex::just() | ex::then([&]() noexcept { successor_thread = std::this_thread::get_id(); });

    // Act
    ex::spawn(ex::within(sut.acquire(), ex::schedule(first.get_scheduler())), token);
    ex::spawn(ex::within(sut.acquire(), ex::schedule(second.get_scheduler())), token);
    ex::spawn(ex::within(sut.acquire(), std::move(work)), token);
    const auto before_exit = successor_thread;
    first.finish();
    std::thread worker{[&] { first.run(); }};
    const auto  worker_id = worker.get_id();
    worker.join();
    const auto after_exit = successor_thread;
    second.finish();
    second.run();
    ex::sync_wait(scope.join());

    // Assert
    EXPECT_EQ(before_exit, std::thread::id{});
    EXPECT_EQ(after_exit, worker_id);
}
