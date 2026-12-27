# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

cmake_minimum_required(VERSION 3.30)
project(beman.gates.formal LANGUAGES NONE)

include(cmake/StdExecFormal.cmake)

# Keep Lake build products out of the user's sender-receiver checkout.
foreach(
    source
    IN
    ITEMS lakefile.toml lake-manifest.json lean-toolchain StdExec.lean
)
    configure_file(
        "${stdexec_formal}/lean/${source}"
        "stdexec-lean/${source}"
        COPYONLY
    )
endforeach()
file(
    CREATE_LINK
        "${stdexec_formal}/lean/StdExec"
        "${CMAKE_CURRENT_BINARY_DIR}/stdexec-lean/StdExec"
    SYMBOLIC
)

configure_file(lean/lean-toolchain lean/lean-toolchain COPYONLY)
configure_file(lean/lakefile.toml lean/lakefile.toml COPYONLY)
configure_file(lean/Gates.lean lean/Gates.lean COPYONLY)
foreach(
    module
    IN
    ITEMS
        AtomicTaskQueue
        Composition
        Correctness
        Deadlock
        Dependencies
        GateClient
        GateProtocol
        GateRefinement
        GateTransitions
        Progress
        QueueDrain
        RwTaskQueue
        SerialGate
        SerializedAccess
        SharedSerialGate
        SynchronizedValue
        TaskQueue
        TaskQueueCompletion
        TaskQueueHistory
        TaskQueueProgress
        TaskQueueRetry
)
    configure_file(
        "lean/Gates/${module}.lean"
        "lean/Gates/${module}.lean"
        COPYONLY
    )
endforeach()
configure_file(lean/Report.lean lean/Report.lean COPYONLY)
# Allow a TLC-only build without a Lean installation.
find_program(LAKE_EXECUTABLE lake)
if(NOT LAKE_EXECUTABLE)
    set(LAKE_EXECUTABLE lake)
endif()
add_custom_target(
    check-lean
    COMMAND "${LAKE_EXECUTABLE}" build --wfail
    COMMAND "${LAKE_EXECUTABLE}" env lean Report.lean
    WORKING_DIRECTORY "${CMAKE_CURRENT_BINARY_DIR}/lean"
    VERBATIM
)

# The upstream runner resolves the manifest and models relative to itself.
configure_file("${stdexec_formal}/tla/check.sh" tla/check.sh COPYONLY)
configure_file(tla/expected.tsv tla/expected.tsv COPYONLY)
file(
    GLOB models
    CONFIGURE_DEPENDS
    RELATIVE "${CMAKE_CURRENT_SOURCE_DIR}"
    tla/*.cfg
    tla/*.tla
    tla/impl/*.cfg
    tla/impl/*.tla
)
set(staged_models "")
foreach(model IN LISTS models)
    get_filename_component(filename "${model}" NAME)
    if(filename IN_LIST staged_models)
        message(FATAL_ERROR "Duplicate TLA+ filename: ${filename}")
    endif()
    list(APPEND staged_models "${filename}")
    configure_file("${model}" "tla/${filename}" COPYONLY)
endforeach()

set(TLA_TIER fast CACHE STRING "TLC configurations to run (fast or all)")
add_custom_target(
    check-tla
    COMMAND
        "${CMAKE_COMMAND}" "-Dlibrary=${stdexec_formal}/tla"
        "-Dtier=${TLA_TIER}" -P
        "${CMAKE_CURRENT_SOURCE_DIR}/cmake/TlaTools.cmake"
    WORKING_DIRECTORY "${CMAKE_CURRENT_BINARY_DIR}/tla"
    VERBATIM
)

add_custom_target(check-formal DEPENDS check-lean check-tla)
