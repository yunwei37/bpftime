#!/usr/bin/env bash
# herd7 weak-memory gate for the llvmbpf BPF_CMPXCHG ordering fix.
#
# The fix raises LLVM atomic ordering Monotonic -> SequentiallyConsistent.
# On the canonical message-passing (MP) litmus, the C11/RC11 axiomatic model
# (c11_partialSC, the LLVM memory-ordering analogue) gives:
#   relaxed-only (buggy)      -> the stale outcome is Sometimes observable
#   release/acquire (fixed)   -> the stale outcome is Never reachable
# This gate asserts exactly those two verdicts and fails on any drift.
set -u
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$HERE/.." && pwd)"
source "$ROOT/tools/env.sh"
ev_require_herd7
TC="$EBPF_VERIFY_HERD7_HOME"
SWITCH="$TC/opam-root/4.14.2"
MODEL="$SWITCH/share/herdtools7/herd/c11_partialSC.cat"
export OPAMROOT="$TC/opam-root"
export PATH="$TC/opam/bin:$SWITCH/bin:$PATH"
rc=0

check() { # litmus expected_token
  local lit="$1" want="$2"
  local out
  out="$(herd7 -model "$MODEL" "$ROOT/litmus/$lit" 2>&1)"
  local obs
  obs="$(echo "$out" | grep -E "^Observation")"
  if echo "$obs" | grep -q "$want"; then
    echo "[PASS] $lit -> $obs"
  else
    echo "[FAIL] $lit expected token '$want', got: $obs" >&2
    rc=1
  fi
}

check MP-relaxed.litmus          "Sometimes"
check MP-release-acquire.litmus  "Never"
exit $rc
