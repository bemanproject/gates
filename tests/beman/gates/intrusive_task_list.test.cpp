// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

#include <beman/gates/detail/intrusive_task_list.hpp>

#include <gtest/gtest.h>

namespace {

using beman::gates::detail::intrusive_task_list;
using beman::gates::detail::task_base;

} // namespace

/// Both removal operations return null on an empty list.
TEST(IntrusiveTaskListTest, EmptyListReturnsNull) {

    // Arrange
    intrusive_task_list sut;

    // Act
    auto* front = sut.pop_front();
    auto* chain = sut.take_all();

    // Assert
    EXPECT_EQ(front, nullptr);
    EXPECT_EQ(chain, nullptr);
    EXPECT_TRUE(sut.empty());
}

/// Each pop detaches the newest task and leaves the remaining tasks linked.
TEST(IntrusiveTaskListTest, PopFrontDetachesTasksInReverseInsertionOrder) {

    // Arrange
    task_base           first;
    task_base           second;
    intrusive_task_list sut;
    sut.push_front(&first);
    sut.push_front(&second);
    ASSERT_FALSE(sut.empty());

    // Act
    auto* front = sut.pop_front();

    // Assert
    ASSERT_EQ(front, &second);
    EXPECT_EQ(front->next_, nullptr);
    EXPECT_FALSE(sut.empty());
    EXPECT_EQ(sut.pop_front(), &first);
    EXPECT_TRUE(sut.empty());
}

/// Taking the whole chain preserves its order and links across list reuse.
TEST(IntrusiveTaskListTest, TakeAllPreservesChainWhenListIsReused) {

    // Arrange
    task_base           first;
    task_base           second;
    task_base           third;
    intrusive_task_list sut;
    sut.push_front(&first);
    sut.push_front(&second);
    sut.push_front(&third);

    // Act
    auto* chain = sut.take_all();

    // Assert
    EXPECT_TRUE(sut.empty());
    ASSERT_EQ(chain, &third);
    EXPECT_EQ(third.next_, &second);
    EXPECT_EQ(second.next_, &first);
    EXPECT_EQ(first.next_, nullptr);

    task_base replacement;
    sut.push_front(&replacement);
    EXPECT_EQ(sut.pop_front(), &replacement);
    EXPECT_TRUE(sut.empty());
    EXPECT_EQ(third.next_, &second);
    EXPECT_EQ(second.next_, &first);
}

/// A popped task can join another list without disturbing its former successor.
TEST(IntrusiveTaskListTest, PoppedTaskCanJoinAnotherList) {

    // Arrange
    task_base           first;
    task_base           second;
    task_base           other;
    intrusive_task_list source;
    intrusive_task_list destination;
    source.push_front(&first);
    source.push_front(&second);
    destination.push_front(&other);

    // Act
    auto* moved = source.pop_front();
    ASSERT_EQ(moved, &second);
    destination.push_front(moved);

    // Assert
    EXPECT_EQ(source.pop_front(), &first);
    EXPECT_TRUE(source.empty());
    EXPECT_EQ(destination.pop_front(), &second);
    EXPECT_EQ(destination.pop_front(), &other);
    EXPECT_TRUE(destination.empty());
}
