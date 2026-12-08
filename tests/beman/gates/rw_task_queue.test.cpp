// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

#include <beman/gates/detail/rw_task_queue.hpp>

#include <gtest/gtest.h>

#include <algorithm>
#include <array>
#include <barrier>
#include <cstddef>
#include <thread>

namespace {

using beman::gates::detail::rw_task_queue;
using beman::gates::detail::task_base;
using access = rw_task_queue::access;

struct test_task : task_base {
    test_task() : task_base{[](task_base* self) noexcept { ++static_cast<test_task*>(self)->start_count; }} {}

    int start_count = 0;
};

void run_tasks(task_base* ready) noexcept {
    while (auto* task = ready) {
        ready       = task->next_;
        task->next_ = nullptr;
        task->execute_(task);
    }
}

} // namespace

TEST(RwTaskQueueTest, ReleaseReturnsNullWithoutWaiters) {

    // Arrange
    rw_task_queue sut;
    test_task     writer;
    sut.enqueue(&writer, access::exclusive);

    // Act
    const auto* ready = sut.release(access::exclusive);

    // Assert
    EXPECT_EQ(ready, nullptr);
}

TEST(RwTaskQueueTest, ReleaseReturnsWriterWithoutStartingIt) {

    // Arrange
    rw_task_queue sut;
    test_task     reader;
    test_task     writer;
    sut.enqueue(&reader, access::shared);
    sut.enqueue(&writer, access::exclusive);

    // Act
    auto* ready = sut.release(access::shared);

    // Assert
    ASSERT_EQ(ready, &writer);
    EXPECT_EQ(writer.start_count, 0);

    run_tasks(ready);
    run_tasks(sut.release(access::exclusive));
}

TEST(RwTaskQueueTest, ReleaseDetachesReturnedWriter) {

    // Arrange
    rw_task_queue sut;
    test_task     holder;
    test_task     first;
    test_task     second;
    sut.enqueue(&holder, access::exclusive);
    sut.enqueue(&first, access::exclusive);
    sut.enqueue(&second, access::exclusive);

    // Act
    auto* ready = sut.release(access::exclusive);

    // Assert
    ASSERT_TRUE(ready == &first || ready == &second);
    EXPECT_EQ(ready->next_, nullptr);

    ready->execute_(ready);
    run_tasks(sut.release(access::exclusive));
    run_tasks(sut.release(access::exclusive));
}

TEST(RwTaskQueueTest, ReleaseReturnsReaderBatchWithoutStartingIt) {

    // Arrange
    rw_task_queue sut;
    test_task     holder;
    test_task     first;
    test_task     second;
    sut.enqueue(&holder, access::exclusive);
    sut.enqueue(&first, access::shared);
    sut.enqueue(&second, access::shared);

    // Act
    auto* ready = sut.release(access::exclusive);

    // Assert
    ASSERT_TRUE(ready == &first || ready == &second);
    auto* other = ready == &first ? &second : &first;
    ASSERT_EQ(ready->next_, other);
    EXPECT_EQ(other->next_, nullptr);
    EXPECT_EQ(first.start_count, 0);
    EXPECT_EQ(second.start_count, 0);

    run_tasks(ready);
    run_tasks(sut.release(access::shared));
    run_tasks(sut.release(access::shared));
}

TEST(RwTaskQueueTest, ReleaseSelectsWriterBeforeWaitingReader) {

    // Arrange
    rw_task_queue sut;
    test_task     holder;
    test_task     reader;
    test_task     writer;
    sut.enqueue(&holder, access::exclusive);
    sut.enqueue(&reader, access::shared);
    sut.enqueue(&writer, access::exclusive);

    // Act
    auto* ready = sut.release(access::exclusive);

    // Assert
    ASSERT_EQ(ready, &writer);

    run_tasks(ready);
    run_tasks(sut.release(access::exclusive));
    run_tasks(sut.release(access::shared));
}

TEST(RwTaskQueueTest, ReleaseLeavesWriterWaitingWhileAnotherReaderIsActive) {

    // Arrange
    rw_task_queue sut;
    test_task     first;
    test_task     second;
    test_task     writer;
    sut.enqueue(&first, access::shared);
    sut.enqueue(&second, access::shared);
    sut.enqueue(&writer, access::exclusive);

    // Act
    const auto* ready = sut.release(access::shared);

    // Assert
    EXPECT_EQ(ready, nullptr);

    run_tasks(sut.release(access::shared));
    run_tasks(sut.release(access::exclusive));
}

TEST(RwTaskQueueTest, ConcurrentReaderReleasesReserveWriterOnce) {

    // Arrange
    rw_task_queue sut;
    test_task     first;
    test_task     second;
    test_task     writer;
    sut.enqueue(&first, access::shared);
    sut.enqueue(&second, access::shared);
    sut.enqueue(&writer, access::exclusive);
    std::barrier start{2};
    task_base*   first_ready = nullptr;

    // Act
    std::thread first_releaser{[&] {
        start.arrive_and_wait();
        first_ready = sut.release(access::shared);
    }};
    start.arrive_and_wait();
    auto* second_ready = sut.release(access::shared);
    first_releaser.join();

    // Assert
    EXPECT_TRUE((first_ready == &writer && second_ready == nullptr) ||
                (second_ready == &writer && first_ready == nullptr));

    run_tasks(first_ready ? first_ready : second_ready);
    run_tasks(sut.release(access::exclusive));
}

TEST(RwTaskQueueTest, TryEnqueueReaderFailsBeforeReleasedWriterStarts) {

    // Arrange
    rw_task_queue sut;
    test_task     holder;
    test_task     writer;
    test_task     reader;
    sut.enqueue(&holder, access::exclusive);
    sut.enqueue(&writer, access::exclusive);
    auto* ready = sut.release(access::exclusive);
    ASSERT_EQ(ready, &writer);

    // Act
    const bool reader_started = sut.try_enqueue(&reader, access::shared);

    // Assert
    EXPECT_FALSE(reader_started);

    run_tasks(ready);
    run_tasks(sut.release(access::exclusive));
}

TEST(RwTaskQueueTest, TryEnqueueWriterFailsBeforeReleasedReadersStart) {

    // Arrange
    rw_task_queue sut;
    test_task     holder;
    test_task     first;
    test_task     second;
    test_task     writer;
    sut.enqueue(&holder, access::exclusive);
    sut.enqueue(&first, access::shared);
    sut.enqueue(&second, access::shared);
    auto* ready = sut.release(access::exclusive);

    // Act
    const bool writer_started = sut.try_enqueue(&writer, access::exclusive);

    // Assert
    EXPECT_FALSE(writer_started);

    run_tasks(ready);
    run_tasks(sut.release(access::shared));
    run_tasks(sut.release(access::shared));
}

TEST(RwTaskQueueTest, ConcurrentTryEnqueueWritersHaveSingleWinner) {

    // Arrange
    constexpr std::size_t                    contender_count = 8;
    rw_task_queue                            sut;
    std::array<test_task, contender_count>   writers;
    std::array<std::thread, contender_count> contenders;
    std::array<bool, contender_count>        accepted{};
    std::barrier                             start{contender_count};

    // Act
    for (std::size_t i = 0; i != contender_count; ++i) {
        contenders[i] = std::thread{[&, i] {
            start.arrive_and_wait();
            accepted[i] = sut.try_enqueue(&writers[i], access::exclusive);
        }};
    }
    for (auto& contender : contenders) {
        contender.join();
    }

    // Assert
    ASSERT_EQ(std::count(accepted.begin(), accepted.end(), true), 1);
    for (std::size_t i = 0; i != contender_count; ++i) {
        EXPECT_EQ(writers[i].start_count, accepted[i] ? 1 : 0);
    }

    run_tasks(sut.release(access::exclusive));
}

TEST(RwTaskQueueTest, ReadersEnqueuedDuringWriterReleaseStartExactlyOnce) {

    // Arrange
    constexpr std::size_t                     producer_count = 8;
    rw_task_queue                             sut;
    test_task                                 writer;
    std::array<test_task, producer_count + 1> readers;
    std::array<std::thread, producer_count>   producers;
    std::barrier                              start{producer_count + 1};
    sut.enqueue(&writer, access::exclusive);
    sut.enqueue(&readers.front(), access::shared);

    // Act
    for (std::size_t i = 0; i != producer_count; ++i) {
        producers[i] = std::thread{[&, i] {
            start.arrive_and_wait();
            sut.enqueue(&readers[i + 1], access::shared);
        }};
    }
    start.arrive_and_wait();
    auto* ready = sut.release(access::exclusive);
    for (auto& producer : producers) {
        producer.join();
    }
    run_tasks(ready);

    // Assert
    for (const auto& reader : readers) {
        EXPECT_EQ(reader.start_count, 1);
    }

    for (std::size_t i = 0; i != readers.size(); ++i) {
        run_tasks(sut.release(access::shared));
    }
}
