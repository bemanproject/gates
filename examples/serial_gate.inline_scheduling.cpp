// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

#include <beman/gates/serial_gate.hpp>
#include <beman/execution/execution.hpp>

#include <print>
#include <semaphore>
#include <thread>
#include <chrono>

using beman::gates::serial_gate;
using namespace beman::execution;
using namespace std::chrono_literals;

namespace {

// TODO: enable these to see the stack base for the current thread.
// void* g_stack_base = nullptr;

void on_thread_start() {
    // TODO: enable these to see the stack base for the current thread.
    // int x        = 0;
    // g_stack_base = &x;
}

ptrdiff_t get_stack_size() {
    // TODO: enable these to see the stack base for the current thread.
    // char x = 0;
    // return static_cast<char*>(g_stack_base) - static_cast<char*>(&x);
    return 0; // Fallback when stack size measurement is disabled.
}

} // namespace

constexpr size_t log_record_size = 1024;

struct log_record {
    explicit log_record(std::string msg) : msg_(std::move(msg)) {}

    const std::string msg_;
    char              buffer_[log_record_size - sizeof(std::string)] = {0};
};

void log_operation(const log_record& record) {
    BEMAN_GATES_PROFILE_SCOPE();
    std::print("Logging operation: {}\n", record.msg_);
    std::print("Stack size: {}\n", get_stack_size());
}

serial_gate    gate;
counting_scope scope;

void add_log_entries(size_t n) {
    std::print("Stack size when adding log entries: {}\n", get_stack_size());
    for (size_t i = 0; i < n; ++i) {
        log_record log("Adding log entry for record " + std::to_string(i));

        auto protected_work = within(gate.acquire(), just() | then([log]() noexcept { log_operation(log); }));

        spawn(std::move(protected_work), scope.get_token());
    }
}

int main() {
    // Add a blocking task
    std::binary_semaphore sem_start(0);
    std::binary_semaphore sem_continue(0);
    std::thread           first_task_thread{[&sem_start, &sem_continue] {
        auto fn = [&sem_start, &sem_continue]() noexcept {
            BEMAN_GATES_PROFILE_SCOPE_NAMED("initial work");
            on_thread_start();
            sem_continue.release();
            std::print("starting...\n");
            sem_start.acquire();
            std::print("done waiting\n");
        };
        auto long_task = within(gate.acquire(), just() | then(std::move(fn)));
        spawn(std::move(long_task), scope.get_token());
    }};

    // Wait for the first task to start.
    sem_continue.acquire();
    BEMAN_GATES_PROFILE_MESSAGE("main thread, after acquire");

    // Add log entries
    add_log_entries(10);

    // Unblock the long task
    std::print("Unblocking the long task\n");
    BEMAN_GATES_PROFILE_MESSAGE("unlock main task");
    sem_start.release();

    // Wait for all to be done
    first_task_thread.join();
    sync_wait(scope.join());
    return 0;
}
