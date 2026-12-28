# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

find_program(BASH_EXECUTABLE bash REQUIRED)
find_program(JAVA_EXECUTABLE java REQUIRED)

set(version v1.8.0)
set(hash b6cd3c359d6b9f5ee8af6699fb8e0e87606cbbff644954fbe79fd8f4b68da6f7)
if(DEFINED ENV{TLA2TOOLS_JAR})
    file(SHA256 "$ENV{TLA2TOOLS_JAR}" actual)
    if(NOT actual STREQUAL hash)
        message(FATAL_ERROR "TLA2TOOLS_JAR must match TLC ${version}")
    endif()
else()
    file(
        DOWNLOAD
            "https://github.com/tlaplus/tlaplus/releases/download/${version}/tla2tools.jar"
        ".tools/tla2tools.jar"
        EXPECTED_HASH "SHA256=${hash}"
        TLS_VERIFY ON
    )
endif()

set(ENV{JAVA_TOOL_OPTIONS}
    "$ENV{JAVA_TOOL_OPTIONS} -DTLA-Library=\"${library}\""
)

# Use the runner's tier selection. Show the model's definition for simple
# one-line properties and keep the configuration directive otherwise.
execute_process(
    COMMAND "${BASH_EXECUTABLE}" check.sh --tier "${tier}" --list
    OUTPUT_VARIABLE selected
    COMMAND_ERROR_IS_FATAL ANY
)
string(REPLACE "\n" ";" selected "${selected}")
foreach(row IN LISTS selected)
    if(row STREQUAL "")
        continue()
    endif()
    string(REPLACE "\t" ";" fields "${row}")
    list(GET fields 0 config)
    list(GET fields 1 model)
    file(
        STRINGS "${config}.cfg"
        checks
        REGEX "^[ \t]*(INVARIANT|PROPERTY)[ \t]+"
    )
    foreach(check IN LISTS checks)
        if(
            check
                MATCHES
                "^[ \t]*(INVARIANT|PROPERTY)[ \t]+([a-zA-Z0-9_]+)[ \t]*$"
        )
            set(kind "${CMAKE_MATCH_1}")
            set(name "${CMAKE_MATCH_2}")
            file(
                STRINGS "${model}.tla"
                formula
                REGEX "^${name}[ \t]*==[ \t]*[^ \t]+"
            )
            if(formula)
                set(check "${kind} ${formula}")
            endif()
        endif()
        message(STATUS "${config}: ${check}")
    endforeach()
endforeach()

execute_process(
    COMMAND "${BASH_EXECUTABLE}" check.sh --tier "${tier}"
    COMMAND_ERROR_IS_FATAL ANY
)
