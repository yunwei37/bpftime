# SPDX-License-Identifier: MIT
#
# LPM_TRIE insert/delete/lookup micro-benchmark. The runtime target carries
# the public map headers and Boost includes transitively.
add_executable(lpm-trie-bench bench_lpm_trie.cpp)
add_dependencies(lpm-trie-bench runtime)
target_link_libraries(lpm-trie-bench PRIVATE runtime pthread
					      ${CMAKE_DL_LIBS})
set_property(TARGET lpm-trie-bench PROPERTY CXX_STANDARD 20)
