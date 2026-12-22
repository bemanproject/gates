// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

#include <beman/gates/ext/cancellable_serial_gate.hpp>
#include <beman/execution/execution.hpp>
#include <gtest/gtest.h>
#include <concepts>
#include <tuple>
#include <utility>

namespace ex = beman::execution;
using namespace beman::gates;

/// Both senders advertise stopped completion. Only `try_acquire()` advertises `busy_error`.
TEST(CancellableSerialGateTest, AcquisitionSignatures) {
    // Arrange
    using gate = cancellable_serial_gate;

    // Act
    using queued    = decltype(gate{}.acquire());
    using immediate = decltype(gate{}.try_acquire());

    // Assert
    static_assert(ex::enter_scope_sender_in<queued, ex::env<>>);
    static_assert(ex::enter_scope_sender_in<immediate, ex::env<>>);
    static_assert(ex::sends_stopped<queued, ex::env<>>);
    static_assert(ex::sends_stopped<immediate, ex::env<>>);
    static_assert(std::same_as<ex::error_types_of_t<queued, ex::env<>, std::tuple>, std::tuple<>>);
    static_assert(std::same_as<ex::error_types_of_t<immediate, ex::env<>, std::tuple>, std::tuple<busy_error>>);
}

/// Retrying from the stopped handler detects a late release because `try_acquire()` would report `busy_error` if the
/// original reservation were still held.
TEST(CancellableSerialGateTest, ReleasesReservationBeforeReportingStopped) {
    // Arrange
    cancellable_serial_gate gate;
    gate.request_stop();
    bool retry_stopped = false;

    // Act
    ex::sync_wait(ex::within(gate.acquire(), ex::just()) | ex::upon_stopped([&] {
                      retry_stopped = !ex::sync_wait(ex::within(gate.try_acquire(), ex::just())).has_value();
                  }));

    // Assert
    EXPECT_TRUE(retry_stopped);
}

/// A sender created before `request_stop()` and started afterward observes the same stop request as later senders.
TEST(CancellableSerialGateTest, StopIsPermanentAndCheckedAtAdmission) {
    // Arrange
    cancellable_serial_gate gate;
    EXPECT_TRUE(ex::sync_wait(ex::within(gate.acquire(), ex::just(1))).has_value());
    EXPECT_TRUE(ex::sync_wait(ex::within(gate.try_acquire(), ex::just(2))).has_value());
    auto pending     = gate.acquire();
    auto pending_try = gate.try_acquire();

    // Act
    const bool first  = gate.request_stop();
    const bool second = gate.request_stop();

    // Assert
    EXPECT_TRUE(first);
    EXPECT_FALSE(second);
    EXPECT_FALSE(ex::sync_wait(ex::within(std::move(pending), ex::just())).has_value());
    EXPECT_FALSE(ex::sync_wait(ex::within(std::move(pending_try), ex::just())).has_value());
    EXPECT_FALSE(ex::sync_wait(ex::within(gate.try_acquire(), ex::just())).has_value());
    EXPECT_FALSE(ex::sync_wait(ex::within(gate.acquire(), ex::just())).has_value());
}

/// Even an acquisition started after `request_stop()` must wait for the holder to exit before reporting cancellation.
TEST(CancellableSerialGateTest, AcquisitionAfterStopWaitsForAdmission) {
    // Arrange
    cancellable_serial_gate gate;
    ex::counting_scope      scope;
    ex::run_loop            loop;
    bool                    ran     = false;
    bool                    stopped = false;
    ex::spawn(ex::within(gate.acquire(), ex::schedule(loop.get_scheduler())), scope.get_token());
    gate.request_stop();

    // Act
    auto work = ex::just() | ex::then([&]() noexcept { ran = true; });
    ex::spawn(ex::within(gate.acquire(), std::move(work)) | ex::upon_stopped([&]() noexcept { stopped = true; }),
              scope.get_token());
    const bool stopped_while_busy = stopped;
    loop.finish();
    loop.run();
    ex::sync_wait(scope.join());

    // Assert
    EXPECT_FALSE(stopped_while_busy);
    EXPECT_TRUE(stopped);
    EXPECT_FALSE(ran);
}

/// The holder has acquired the gate when cancellation is requested, but its scheduled work has yet to run. Until it
/// exits, queued acquisitions remain pending and `try_acquire()` reports `busy_error`.
TEST(CancellableSerialGateTest, RunningWorkFinishesAndAllWaitersStop) {
    // Arrange
    cancellable_serial_gate gate;
    ex::counting_scope      scope;
    ex::run_loop            loop;
    bool                    finished = false;
    int                     stopped  = 0;
    auto holder = ex::schedule(loop.get_scheduler()) | ex::then([&]() noexcept { finished = true; });
    ex::spawn(ex::within(gate.acquire(), std::move(holder)), scope.get_token());
    for (int i = 0; i < 32; ++i) {
        auto work = ex::just() | ex::then([]() noexcept { ADD_FAILURE() << "Cancelled work ran"; });
        ex::spawn(ex::within(gate.acquire(), std::move(work)) | ex::upon_stopped([&]() noexcept { ++stopped; }),
                  scope.get_token());
    }

    // Act
    gate.request_stop();
    EXPECT_EQ(stopped, 0);
    EXPECT_THROW((void)ex::sync_wait(ex::within(gate.try_acquire(), ex::just())), busy_error);
    loop.finish();
    loop.run();
    ex::sync_wait(scope.join());

    // Assert
    EXPECT_TRUE(finished);
    EXPECT_EQ(stopped, 32);
    EXPECT_FALSE(ex::sync_wait(ex::within(gate.try_acquire(), ex::just())).has_value());
}
