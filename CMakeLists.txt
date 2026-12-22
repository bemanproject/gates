# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

cmake_minimum_required(VERSION 3.30...4.3)

include(infra/cmake/enable-experimental-import-std.cmake)

project(
    beman.gates
    DESCRIPTION "Asynchronous synchronization primitives"
    LANGUAGES CXX
    VERSION 0.1.0
)

# [CMAKE.SKIP_TESTS]
option(
    BEMAN_GATES_BUILD_TESTS
    "Enable building tests and test infrastructure. Default: ${PROJECT_IS_TOP_LEVEL}. Values: { ON, OFF }."
    ${PROJECT_IS_TOP_LEVEL}
)

# [CMAKE.SKIP_EXAMPLES]
option(
    BEMAN_GATES_BUILD_EXAMPLES
    "Enable building examples. Default: ${PROJECT_IS_TOP_LEVEL}. Values: { ON, OFF }."
    ${PROJECT_IS_TOP_LEVEL}
)

option(BEMAN_GATES_USE_MODULES "Provide beman.gates as a C++ module" OFF)
option(BEMAN_GATES_ENABLE_TRACY "Enable Tracy profiling support" OFF)

if(BEMAN_GATES_USE_MODULES)
    set(CMAKE_CXX_SCAN_FOR_MODULES ON)
endif()

include(FetchContent)

FetchContent_Declare(
    execution
    # SOURCE_DIR ${CMAKE_SOURCE_DIR}/../execution
    GIT_REPOSITORY https://github.com/bemanproject/execution
    GIT_TAG 3b4f7cddf83ecc537ce8ba849b47fe6a194ae859
    # Older 0.3.0 installations lack nest_scopes and would bypass the pinned commit.
    # Re-enable package discovery once we can require a version that provides nest_scopes.
    # FIND_PACKAGE_ARGS
    #     0.3.0
    #     EXACT
    #     NAMES beman.execution
    #     COMPONENTS execution_headers
)
# Clang cannot export fortified glibc functions from libstdc++'s std module.
if(
    CMAKE_CXX_COMPILER_ID STREQUAL "Clang"
    AND "stdc++" IN_LIST CMAKE_CXX_IMPLICIT_LINK_LIBRARIES
)
    option(BEMAN_USE_STD_MODULE "Enable import std in beman.execution" OFF)
endif()
FetchContent_MakeAvailable(execution)

if(BEMAN_GATES_ENABLE_TRACY AND NOT TARGET Tracy::TracyClient)
    FetchContent_Declare(
        tracy
        GIT_REPOSITORY https://github.com/wolfpld/tracy.git
        GIT_TAG 05cceee0df3b8d7c6fa87e9638af311dbabc63cb # v0.13.1
        FIND_PACKAGE_ARGS NAMES Tracy CONFIG
    )
    FetchContent_MakeAvailable(tracy)
endif()

set(BEMAN_GATES_ENABLE_PROFILING ${BEMAN_GATES_ENABLE_TRACY})
message(
    STATUS
    "beman.gates profiling: ${BEMAN_GATES_ENABLE_PROFILING} (Tracy: ${BEMAN_GATES_ENABLE_TRACY})"
)

configure_file(
    "${PROJECT_SOURCE_DIR}/include/beman/gates/config_generated.hpp.in"
    "${PROJECT_BINARY_DIR}/include/beman/gates/config_generated.hpp"
    @ONLY
)

# for find of beman_install_library and configure_build_telemetry
include(infra/cmake/beman-install-library.cmake)
include(infra/cmake/BuildTelemetryConfig.cmake)

if(BEMAN_GATES_USE_MODULES)
    add_library(beman.gates STATIC)
else()
    add_library(beman.gates INTERFACE)
endif()
add_library(beman::gates ALIAS beman.gates)

if(BEMAN_GATES_USE_MODULES)
    target_sources(
        beman.gates
        PUBLIC
            FILE_SET CXX_MODULES
            FILE_SET HEADERS
                BASE_DIRS
                    "${CMAKE_CURRENT_SOURCE_DIR}/include"
                    "${CMAKE_CURRENT_BINARY_DIR}/include"
    )
    set_target_properties(beman.gates PROPERTIES CXX_MODULE_STD ON)
    target_compile_features(beman.gates PUBLIC cxx_std_23)
else()
    target_sources(
        beman.gates
        PUBLIC
            FILE_SET HEADERS
                BASE_DIRS
                    "${CMAKE_CURRENT_SOURCE_DIR}/include"
                    "${CMAKE_CURRENT_BINARY_DIR}/include"
    )
    set_target_properties(
        beman.gates
        PROPERTIES VERIFY_INTERFACE_HEADER_SETS ${PROJECT_IS_TOP_LEVEL}
    )
endif()

if(BEMAN_GATES_USE_MODULES)
    target_link_libraries(beman.gates PUBLIC beman::execution_headers)
    if(BEMAN_GATES_ENABLE_TRACY)
        target_link_libraries(beman.gates PUBLIC Tracy::TracyClient)
    endif()
else()
    target_link_libraries(beman.gates INTERFACE beman::execution_headers)
    if(BEMAN_GATES_ENABLE_TRACY)
        target_link_libraries(beman.gates INTERFACE Tracy::TracyClient)
    endif()
endif()

add_subdirectory(include/beman/gates)

set(beman_gates_dependencies [===[beman.execution 0.3.0 EXACT]===])
if(BEMAN_GATES_ENABLE_TRACY)
    list(APPEND beman_gates_dependencies [===[Tracy CONFIG]===])
endif()
beman_install_library(beman.gates TARGETS beman.gates
    DEPENDENCIES ${beman_gates_dependencies}
)
configure_build_telemetry()

if(BEMAN_GATES_BUILD_TESTS)
    enable_testing()
    add_subdirectory(tests/beman/gates)
endif()

if(BEMAN_GATES_BUILD_EXAMPLES)
    add_subdirectory(examples)
endif()
