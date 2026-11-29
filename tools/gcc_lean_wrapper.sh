#!/usr/bin/env bash
# gcc wrapper used as LEAN_CC so Lean emits native code via the system gcc
# instead of the bundled clang (which requires glibc >= 2.29, unavailable on
# this Debian buster host with glibc 2.28). It appends the Lean toolchain's lib
# directory so the shipped static libc++/gmp/uv/ssl/crypto archives resolve.
#
# Self-locating: no absolute paths, works from any working directory.
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
source "$HERE/env.sh"
ev_require_lean
LEAN_LIB="$EBPF_VERIFY_LEAN_HOME/lib"
exec /usr/bin/gcc "$@" "-L$LEAN_LIB"
