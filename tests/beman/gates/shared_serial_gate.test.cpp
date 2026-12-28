// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

#include <beman/gates/shared_serial_gate.hpp>
#include <beman/execution/execution.hpp>

#include "completion_call_depth.hpp"
#include "gate_signatures.hpp"

#include <gtest/gtest.h>

#include <atomic>
#include <concepts>
#include <functional>
#include <future>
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

TEST(SharedSerialGateTest, AcquisitionFunctionsReturnScopes) {
    // Arrange
    using acquire_t            = decltype(shared_serial_gate{}.acquire());
    using try_acquire_t        = decltype(shared_serial_gate{}.try_acquire());
    using acquire_shared_t     = decltype(shared_serial_gate{}.acquire_shared());
    using try_acquire_shared_t = decltype(shared_serial_gate{}.try_acquire_shared());

    // Act and Assert
    static_assert(ex::enter_scope_sender_in<acquire_t>);
    check_signatures<acquire_t, acquisition::ordinary>();
    static_assert(ex::enter_scope_sender_in<try_acquire_t>);
    check_signatures<try_acquire_t, acquisition::speculative>();
    static_assert(ex::enter_scope_sender_in<acquire_shared_t>);
    check_signatures<acquire_shared_t, acquisition::ordinary>();
    static_assert(ex::enter_scope_sender_in<try_acquire_shared_t>);
    check_signatures<try_acquire_shared_t, acquisition::speculative>();
}

TEST(SharedSerialGateTest, ConstructionDestructionAndAcquisitionAreNothrow) {
    static_assert(std::is_nothrow_default_constructible_v<shared_serial_gate>);
    static_assert(std::is_nothrow_destructible_v<shared_serial_gate>);
    static_assert(noexcept(std::declval<shared_serial_gate&>().acquire()));
    static_assert(noexcept(std::declval<shared_serial_gate&>().try_acquire()));
    static_assert(noexcept(std::declval<shared_serial_gate&>().acquire_shared()));
    static_assert(noexcept(std::declval<shared_serial_gate&>().try_acquire_shared()));
}

TEST(SharedSerialGateTest, IsNonCopyableAndNonMovable) {
    // Act and Assert
    static_assert(!std::copy_constructible<shared_serial_gate>);
    static_assert(!std::move_constructible<shared_serial_gate>);
}

TEST(SharedSerialGateTest, SharedAccessesCanOverlap) {
    // Arrange
    shared_serial_gate    sut;
    std::binary_semaphore first_started{0};
    std::binary_semaphore release_first{0};
    std::binary_semaphore second_started{0};
    std::atomic<bool>     second_invoked{false};

    // Act
    std::thread first{[&] {
        ex::sync_wait(ex::within(sut.try_acquire_shared(), ex::just() | ex::then([&] {
                                                               first_started.release();
                                                               release_first.acquire();
                                                           })));
    }};
    first_started.acquire();

    std::thread second{[&] {
        ex::sync_wait(ex::within(sut.acquire_shared(), ex::just() | ex::then([&] {
                                                           second_invoked.store(true, std::memory_order_relaxed);
                                                           second_started.release();
                                                       })));
    }};

    second_started.acquire();

    // Assert
    EXPECT_TRUE(second_invoked.load(std::memory_order_relaxed));

    release_first.release();
    first.join();
    second.join();
}

TEST(SharedSerialGateTest, WriterPreferenceBlocksReadersBehindWaitingWriter) {
    // Arrange
    shared_serial_gate sut;
    ex::counting_scope scope;
    ex::run_loop       first_reader_loop;
    ex::run_loop       writer_loop;
    const auto         token                = scope.get_token();
    bool               later_reader_started = false;

    auto later_reader = ex::just() | ex::then([&]() noexcept { later_reader_started = true; });

    // Act
    ex::spawn(ex::within(sut.acquire_shared(), ex::schedule(first_reader_loop.get_scheduler())), token);
    ex::spawn(ex::within(sut.acquire(), ex::schedule(writer_loop.get_scheduler())), token);
    ex::spawn(ex::within(sut.acquire_shared(), std::move(later_reader)), token);

    first_reader_loop.finish();
    first_reader_loop.run();
    const bool reader_started_before_writer_release = later_reader_started;

    writer_loop.finish();
    writer_loop.run();
    ex::sync_wait(scope.join());

    // Assert
    EXPECT_FALSE(reader_started_before_writer_release);
    EXPECT_TRUE(later_reader_started);
}

namespace {

void check_exclusive_access_blocks(auto acquire_contender) {
    // Arrange
    shared_serial_gate sut;
    ex::counting_scope scope;
    ex::run_loop       writer_loop;
    const auto         token             = scope.get_token();
    bool               contender_started = false;

    auto contender = ex::just() | ex::then([&]() noexcept { contender_started = true; });

    // Act
    ex::spawn(ex::within(sut.acquire(), ex::schedule(writer_loop.get_scheduler())), token);
    ex::spawn(ex::within(std::invoke(acquire_contender, sut), std::move(contender)), token);
    const bool contender_started_before_release = contender_started;

    writer_loop.finish();
    writer_loop.run();
    ex::sync_wait(scope.join());

    // Assert
    EXPECT_FALSE(contender_started_before_release);
    EXPECT_TRUE(contender_started);
}

} // namespace

TEST(SharedSerialGateTest, ExclusiveAccessBlocksSharedAccess) {
    check_exclusive_access_blocks(&shared_serial_gate::acquire_shared);
}

TEST(SharedSerialGateTest, ExclusiveAccessBlocksAnotherExclusiveAccess) {
    check_exclusive_access_blocks(&shared_serial_gate::acquire);
}

TEST(SharedSerialGateTest, TryAccessReportsBusyForIncompatibleAccess) {
    // Arrange
    shared_serial_gate sut;
    ex::counting_scope scope;
    ex::run_loop       reader_loop;
    ex::run_loop       writer_loop;
    const auto         token          = scope.get_token();
    bool               exclusive_busy = false;
    bool               shared_busy    = false;

    auto record_busy = [](bool& busy) { return ex::upon_error([&busy](const busy_error&) noexcept { busy = true; }); };

    // Act
    ex::spawn(ex::within(sut.acquire_shared(), ex::schedule(reader_loop.get_scheduler())), token);
    ex::spawn(ex::within(sut.try_acquire(), ex::just()) | record_busy(exclusive_busy), token);
    const bool exclusive_reported_busy = exclusive_busy;
    reader_loop.finish();
    reader_loop.run();

    ex::spawn(ex::within(sut.acquire(), ex::schedule(writer_loop.get_scheduler())), token);
    ex::spawn(ex::within(sut.try_acquire_shared(), ex::just()) | record_busy(shared_busy), token);
    const bool shared_reported_busy = shared_busy;
    writer_loop.finish();
    writer_loop.run();
    ex::sync_wait(scope.join());

    const bool exclusive_succeeded = ex::sync_wait(ex::within(sut.try_acquire(), ex::just())).has_value();

    // Assert
    EXPECT_TRUE(exclusive_reported_busy);
    EXPECT_TRUE(shared_reported_busy);
    EXPECT_TRUE(exclusive_succeeded);
}

TEST(SharedSerialGateTest, ReleasingWriterDispatchesEveryReaderInTheBatch) {
    // Arrange
    shared_serial_gate sut;
    ex::counting_scope scope;
    ex::run_loop       holder_loop;
    int                readers_started             = 0;
    int                readers_started_before_join = 0;

    // Act
    ex::spawn(ex::within(sut.acquire(), ex::schedule(holder_loop.get_scheduler())), scope.get_token());
    auto reader = ex::within(sut.acquire_shared(), ex::just() | ex::then([&]() noexcept { ++readers_started; }));
    ex::spawn(reader, scope.get_token());
    ex::spawn(reader, scope.get_token());
    holder_loop.finish();
    holder_loop.run();
    readers_started_before_join = readers_started;
    ex::sync_wait(scope.join());

    // Assert
    ASSERT_EQ(readers_started_before_join, 2);
}

TEST(SharedSerialGateTest, QueuedWritersCompleteWithBoundedStackDepth) {
    // Arrange
    constexpr int         writer_count = 512;
    shared_serial_gate    sut;
    ex::counting_scope    scope;
    ex::run_loop          holder_loop;
    completion_call_depth depth;
    const auto            token = scope.get_token();

    // Act
    ex::spawn(ex::within(sut.acquire(), ex::schedule(holder_loop.get_scheduler())), token);
    for (int i = 0; i < writer_count; ++i) {
        ex::spawn(ex::within(sut.acquire(), measure_completion_call_depth(depth)), token);
    }
    holder_loop.finish();
    holder_loop.run();
    ex::sync_wait(scope.join());

    // Assert
    EXPECT_EQ(depth.maximum, 1);
}

TEST(SharedSerialGateTest, SynchronousReaderExitsBeforeNextReaderInBatchStarts) {
    // Arrange
    shared_serial_gate sut;
    ex::counting_scope scope;
    ex::run_loop       holder_loop;
    const auto         token                            = scope.get_token();
    int                readers_completed                = 0;
    int                completions_at_last_reader_start = -1;

    auto body = ex::just() | ex::then([&]() noexcept { completions_at_last_reader_start = readers_completed; });

    // Act
    auto reader = ex::within(sut.acquire_shared(), body) | ex::then([&]() noexcept { ++readers_completed; });
    ex::spawn(ex::within(sut.acquire(), ex::schedule(holder_loop.get_scheduler())), token);
    ex::spawn(reader, token);
    ex::spawn(reader, token);
    holder_loop.finish();
    holder_loop.run();
    ex::sync_wait(scope.join());

    // Assert
    EXPECT_EQ(completions_at_last_reader_start, 1);
    EXPECT_EQ(readers_completed, 2);
}

TEST(SharedSerialGateTest, WaitingWriterRunsOnLastReadersCompletionThread) {
    // Arrange
    shared_serial_gate sut;
    ex::counting_scope scope;
    ex::run_loop       holder_loop;
    ex::run_loop       first_reader_loop;
    ex::run_loop       last_reader_loop;
    const auto         token = scope.get_token();
    std::thread::id    writer_thread;

    auto writer = ex::just() | ex::then([&]() noexcept { writer_thread = std::this_thread::get_id(); });

    // Act
    ex::spawn(ex::within(sut.acquire(), ex::schedule(holder_loop.get_scheduler())), token);
    ex::spawn(ex::within(sut.acquire_shared(), ex::schedule(first_reader_loop.get_scheduler())), token);
    ex::spawn(ex::within(sut.acquire_shared(), ex::schedule(last_reader_loop.get_scheduler())), token);
    holder_loop.finish();
    holder_loop.run();

    ex::spawn(ex::within(sut.acquire(), std::move(writer)), token);
    first_reader_loop.finish();
    first_reader_loop.run();
    const auto thread_after_first_reader = writer_thread;

    last_reader_loop.finish();
    std::thread worker{[&] { last_reader_loop.run(); }};
    const auto  worker_id = worker.get_id();
    worker.join();
    ex::sync_wait(scope.join());

    // Assert
    EXPECT_EQ(thread_after_first_reader, std::thread::id{});
    EXPECT_EQ(writer_thread, worker_id);
}

TEST(SharedSerialGateTest, QueuedReaderCanCompleteNestedSharedAccessInline) {
    // Arrange
    shared_serial_gate sut;
    ex::counting_scope scope;
    ex::run_loop       holder_loop;
    const auto         token            = scope.get_token();
    bool               inner_completed  = false;
    bool               completed_inline = false;

    // Act
    auto inner = ex::within(sut.acquire_shared(), ex::just()) | ex::then([&]() noexcept { inner_completed = true; });
    auto outer = ex::just() | ex::then([&]() noexcept {
                     ex::spawn(std::move(inner), token);
                     completed_inline = inner_completed;
                 });

    ex::spawn(ex::within(sut.acquire(), ex::schedule(holder_loop.get_scheduler())), token);
    ex::spawn(ex::within(sut.acquire_shared(), std::move(outer)), token);
    holder_loop.finish();
    holder_loop.run();
    ex::sync_wait(scope.join());

    // Assert
    EXPECT_TRUE(completed_inline);
}
