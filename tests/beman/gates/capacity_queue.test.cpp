// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

#include <beman/gates/detail/capacity_queue.hpp>

#include <gtest/gtest.h>

#include <array>
#include <atomic>
#include <barrier>
#include <chrono>
#include <cstddef>
#include <semaphore>
#include <thread>

namespace {

using beman::gates::detail::capacity_queue;
using beman::gates::detail::task_base;

/// A task that counts its callback invocations.
struct test_task : task_base {
    test_task() : task_base{[](task_base* self) noexcept { ++static_cast<test_task*>(self)->start_count; }} {}

    /// The number of callback invocations.
    int start_count = 0;
};

/// Shared accounting for task starts and completions.
struct completion_tracker {
    /// The number of starts the completer has yet to account for.
    std::atomic<int> active{0};
    /// Whether the number of active tasks ever exceeded capacity.
    std::atomic<bool> exceeded_capacity{false};
    /// One permit per start, consumed by the completer before releasing a slot.
    std::counting_semaphore<> started{0};
};

/// A task that signals the completer on each start and checks the active task limit.
struct tracked_task : task_base {
    tracked_task()
        : task_base{[](task_base* self) noexcept {
              auto& task = *static_cast<tracked_task*>(self);
              ++task.start_count;
              if (++task.tracker->active > task.capacity) {
                  task.tracker->exceeded_capacity = true;
              }
              task.tracker->started.release();
          }} {}

    /// The shared tracker, set before enqueueing and kept alive through all callbacks.
    completion_tracker* tracker = nullptr;
    /// The queue's slot limit, set before enqueueing.
    int capacity = 0;
    /// The number of callback invocations.
    std::atomic<int> start_count{0};
};

} // namespace

/// Enqueue starts each task inline while there is room.
TEST(CapacityQueueTest, EnqueueStartsTasksUpToCapacity) {

    // Arrange
    capacity_queue sut{2};
    test_task      first;
    test_task      second;

    // Act
    sut.enqueue(&first);
    sut.enqueue(&second);

    // Assert
    EXPECT_EQ(first.start_count, 1);
    EXPECT_EQ(second.start_count, 1);
    EXPECT_EQ(sut.release(), nullptr);
    EXPECT_EQ(sut.release(), nullptr);
}

/// The caller starts the waiter returned by `release()`.
TEST(CapacityQueueTest, EnqueueWaitsWhenQueueIsFull) {

    // Arrange
    capacity_queue sut{1};
    test_task      holder;
    test_task      waiter;

    // Act
    sut.enqueue(&holder);
    sut.enqueue(&waiter);

    // Assert
    EXPECT_EQ(waiter.start_count, 0);
    auto* ready = sut.release();
    ASSERT_EQ(ready, &waiter);
    ready->execute_(ready);
    EXPECT_EQ(waiter.start_count, 1);
    EXPECT_EQ(sut.release(), nullptr);
}

/// A successful attempt starts the task before returning.
TEST(CapacityQueueTest, TryEnqueueStartsImmediatelyWhenSlotIsFree) {

    // Arrange
    capacity_queue sut{1};
    test_task      task;

    // Act
    const bool admitted = sut.try_enqueue(&task);

    // Assert
    ASSERT_TRUE(admitted);
    EXPECT_EQ(task.start_count, 1);
    EXPECT_EQ(sut.release(), nullptr);
}

/// Both admission paths can fill slots. A rejected attempt leaves no waiter.
TEST(CapacityQueueTest, TryEnqueueReusesReleasedSlot) {

    // Arrange
    capacity_queue sut{2};
    test_task      first;
    test_task      second;
    test_task      retry;

    // Act
    sut.enqueue(&first);
    ASSERT_TRUE(sut.try_enqueue(&second));
    const bool admitted = sut.try_enqueue(&retry);

    // Assert
    EXPECT_FALSE(admitted);
    EXPECT_EQ(first.start_count, 1);
    EXPECT_EQ(second.start_count, 1);
    EXPECT_EQ(retry.start_count, 0);
    ASSERT_EQ(sut.release(), nullptr);
    EXPECT_TRUE(sut.try_enqueue(&retry));
    EXPECT_EQ(retry.start_count, 1);
    EXPECT_EQ(sut.release(), nullptr);
    EXPECT_EQ(sut.release(), nullptr);
}

/// Each release transfers one slot to a detached waiter, even while another task runs.
TEST(CapacityQueueTest, ReleaseReservesOneWaiterBeforeItStarts) {

    // Arrange
    capacity_queue sut{2};
    test_task      first;
    test_task      second;
    test_task      waiting;
    test_task      other;
    test_task      probe;
    sut.enqueue(&first);
    sut.enqueue(&second);
    sut.enqueue(&waiting);
    sut.enqueue(&other);

    // Act
    auto* ready = sut.release();

    // Assert
    ASSERT_TRUE(ready == &waiting || ready == &other);
    EXPECT_EQ(ready->next_, nullptr);
    EXPECT_EQ(waiting.start_count, 0);
    EXPECT_EQ(other.start_count, 0);
    EXPECT_FALSE(sut.try_enqueue(&probe));

    ready->execute_(ready);
    auto* next = sut.release();
    ASSERT_EQ(next, ready == &waiting ? &other : &waiting);
    EXPECT_EQ(next->next_, nullptr);
    next->execute_(next);
    EXPECT_EQ(waiting.start_count, 1);
    EXPECT_EQ(other.start_count, 1);
    EXPECT_EQ(sut.release(), nullptr);
    EXPECT_EQ(sut.release(), nullptr);
}

/// Simultaneous attempts must share the same capacity limit.
TEST(CapacityQueueTest, ConcurrentTryEnqueueFillsExactlyThreeSlots) {

    // Arrange
    constexpr std::size_t      capacity = 3;
    capacity_queue             sut{capacity};
    std::array<test_task, 8>   tasks;
    std::array<bool, 8>        admitted{};
    std::array<std::thread, 8> producers;
    std::barrier               start{tasks.size()};

    // Act
    for (std::size_t i = 0; i < tasks.size(); ++i) {
        producers[i] = std::thread([&, i] {
            start.arrive_and_wait();
            admitted[i] = sut.try_enqueue(&tasks[i]);
        });
    }
    for (auto& producer : producers) {
        producer.join();
    }

    // Assert
    std::size_t winners = 0;
    for (std::size_t i = 0; i < tasks.size(); ++i) {
        EXPECT_EQ(tasks[i].start_count, admitted[i] ? 1 : 0);
        if (admitted[i]) {
            ++winners;
            EXPECT_EQ(sut.release(), nullptr);
        }
    }
    EXPECT_EQ(winners, capacity);
}

/// Both waiters hold slots before either callback runs.
TEST(CapacityQueueTest, ConcurrentReleasesReserveDistinctWaiters) {

    // Arrange
    capacity_queue sut{2};
    test_task      first;
    test_task      second;
    test_task      waiting;
    test_task      other;
    test_task      probe;
    sut.enqueue(&first);
    sut.enqueue(&second);
    sut.enqueue(&waiting);
    sut.enqueue(&other);
    std::barrier start{2};
    task_base*   first_ready = nullptr;

    // Act
    std::thread releaser{[&] {
        start.arrive_and_wait();
        first_ready = sut.release();
    }};
    start.arrive_and_wait();
    auto* second_ready = sut.release();
    releaser.join();

    // Assert
    ASSERT_TRUE((first_ready == &waiting && second_ready == &other) ||
                (first_ready == &other && second_ready == &waiting));
    EXPECT_EQ(first_ready->next_, nullptr);
    EXPECT_EQ(second_ready->next_, nullptr);
    EXPECT_EQ(waiting.start_count, 0);
    EXPECT_EQ(other.start_count, 0);
    EXPECT_FALSE(sut.try_enqueue(&probe));
    first_ready->execute_(first_ready);
    second_ready->execute_(second_ready);
    EXPECT_EQ(waiting.start_count, 1);
    EXPECT_EQ(other.start_count, 1);
    EXPECT_EQ(sut.release(), nullptr);
    EXPECT_EQ(sut.release(), nullptr);
}

/// Each callback signals completion so the completer can release a slot while producers continue enqueueing.
TEST(CapacityQueueTest, ConcurrentProducersAndCompleterStartEveryTaskOnce) {

    // Arrange
    constexpr int                                                 capacity           = 3;
    constexpr std::size_t                                         producer_count     = 8;
    constexpr std::size_t                                         tasks_per_producer = 64;
    capacity_queue                                                sut{capacity};
    completion_tracker                                            tracker;
    std::array<tracked_task, producer_count * tasks_per_producer> tasks;
    for (auto& task : tasks) {
        task.tracker  = &tracker;
        task.capacity = capacity;
    }
    std::array<std::thread, producer_count> producers;
    std::barrier                            start{producer_count + 1};

    // Act
    for (std::size_t i = 0; i < producer_count; ++i) {
        producers[i] = std::thread([&, i] {
            start.arrive_and_wait();
            for (std::size_t j = 0; j < tasks_per_producer; ++j) {
                sut.enqueue(&tasks[i * tasks_per_producer + j]);
            }
        });
    }
    start.arrive_and_wait();
    std::size_t completed = 0;
    while (completed < tasks.size() && tracker.started.try_acquire_for(std::chrono::seconds{5})) {
        --tracker.active;
        ++completed;
        if (auto* ready = sut.release()) {
            ready->execute_(ready);
        }
    }
    for (auto& producer : producers) {
        producer.join();
    }

    // Assert
    EXPECT_EQ(completed, tasks.size());
    EXPECT_FALSE(tracker.exceeded_capacity.load());
    EXPECT_EQ(tracker.active.load(), 0);
    for (const auto& task : tasks) {
        EXPECT_EQ(task.start_count.load(), 1);
    }
}

/// A callback can queue a successor and transfer its own slot before returning.
TEST(CapacityQueueTest, ReentrantEnqueueAndReleaseStartSuccessor) {

    // Arrange
    capacity_queue sut{1};
    test_task      successor;
    /// A task that hands its slot to its successor from within its callback.
    struct completing_task : task_base {
        /// The queue holding this task's slot.
        capacity_queue* queue;
        /// The task to enqueue before releasing the slot.
        test_task* successor;
    };
    completing_task first{{[](task_base* self) noexcept {
                              auto& task = *static_cast<completing_task*>(self);
                              task.queue->enqueue(task.successor);
                              EXPECT_EQ(task.successor->start_count, 0);
                              auto* ready = task.queue->release();
                              ASSERT_EQ(ready, task.successor);
                              ready->execute_(ready);
                          }},
                          &sut,
                          &successor};

    // Act
    sut.enqueue(&first);

    // Assert
    EXPECT_EQ(successor.start_count, 1);
    EXPECT_EQ(sut.release(), nullptr);
}
