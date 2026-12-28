# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

set(SENDER_RECEIVER_SOURCE_DIR
    ""
    CACHE PATH
    "Use an existing sender-receiver checkout instead of fetching one"
)
if(SENDER_RECEIVER_SOURCE_DIR)
    set(sender_receiver_root "${SENDER_RECEIVER_SOURCE_DIR}")
else()
    find_package(Git REQUIRED)
    set(revision d6a196b6af73266b60f84a70c63ce347840c5fd8)
    set(sender_receiver_root
        "${CMAKE_CURRENT_BINARY_DIR}/sender-receiver-${revision}"
    )
    if(NOT EXISTS "${sender_receiver_root}/formal/lean/lakefile.toml")
        file(MAKE_DIRECTORY "${sender_receiver_root}")
        function(sender_receiver_git)
            execute_process(
                COMMAND "${GIT_EXECUTABLE}" ${ARGV}
                WORKING_DIRECTORY "${sender_receiver_root}"
                COMMAND_ERROR_IS_FATAL ANY
            )
        endfunction()
        sender_receiver_git(init -q)
        sender_receiver_git(config remote.origin.url https://github.com/cplusplus/sender-receiver.git)
        sender_receiver_git(sparse-checkout set --no-cone /formal/)
        sender_receiver_git(fetch --depth=1 --filter=blob:none origin "${revision}")
        sender_receiver_git(checkout --detach FETCH_HEAD)
    endif()
endif()

set(stdexec_formal "${sender_receiver_root}/formal")
file(READ "${stdexec_formal}/lean/lean-toolchain" upstream_toolchain)
file(READ "${CMAKE_CURRENT_SOURCE_DIR}/lean/lean-toolchain" toolchain)
if(NOT toolchain STREQUAL upstream_toolchain)
    message(
        FATAL_ERROR
        "Align lean/lean-toolchain with ${stdexec_formal}/lean/lean-toolchain"
    )
endif()
