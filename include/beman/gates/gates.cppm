module;

#include <beman/gates/config.hpp>
#include <beman/execution/execution.hpp>
#include <beman/gates/detail/profiling.hpp>

export module beman.gates;

import std;

#define BEMAN_GATES_INCLUDED_FROM_INTERFACE_UNIT
export {
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Winclude-angled-in-module-purview"
#include <beman/gates/gates.hpp>
#pragma clang diagnostic pop
}
