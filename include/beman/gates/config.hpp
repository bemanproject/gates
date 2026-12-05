// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

#ifndef BEMAN_GATES_CONFIG_HPP
#define BEMAN_GATES_CONFIG_HPP

#if !defined(__has_include) || __has_include(<beman/gates/config_generated.hpp>)
    #include <beman/gates/config_generated.hpp>
#else
    #define BEMAN_GATES_USE_MODULES() 0
    #define BEMAN_GATES_ENABLE_TRACY() 0
    #define BEMAN_GATES_ENABLE_PROFILING() 0
#endif

#if BEMAN_GATES_ENABLE_TRACY() && !defined(TRACY_ENABLE)
    #error "Tracy support requires a Tracy client built with TRACY_ENABLE."
#endif

#endif
