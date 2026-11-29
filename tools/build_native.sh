#!/usr/bin/env bash
# Build the native ebpf_oracle ELF without the bundled clang/glibc dependency.
#
# Lean 4.36's bundled clang needs glibc >= 2.29 but this host has glibc 2.28.
# LEAN_CC redirects leanc's C compiler to the system gcc through a wrapper that
# also adds the toolchain's static-library search path. The resulting binary is
# a normal dynamically-linked ELF runnable directly (no Lean VM needed).
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$HERE/.." && pwd)"
source "$ROOT/tools/env.sh"
ev_require_lean
export PATH="$EBPF_VERIFY_LEAN_HOME/bin:$PATH"
export LEAN_CC="$HERE/gcc_lean_wrapper.sh"
cd "$ROOT"
lake build ebpf_oracle
echo "native binary: $ROOT/.lake/build/bin/ebpf_oracle"
