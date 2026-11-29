#!/usr/bin/env bash
# Single self-contained verification entry point for the bpftime-formal package.
#
# Runs every offline check and exits non-zero on the first failing stage:
#   1. lake build of the full BpftimeFormal library (all unbounded theorems)
#   2. VM execution of the ebpf_oracle differential vectors
#   3. source-level AxiomAudit (sorry/admit must be absent)
#   4. Lean #print axioms audit (no sorryAx anywhere)
#   5. Mem bv_decide positive/negative gate
#   6. the four CBMC bounded-model triad gates (stride, hash slot, ringbuf,
#      helper pointer/buffer contracts)
#
# No network, no native codegen (the Lean VM path avoids the glibc-clang issue).
set -u
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$HERE/.." && pwd)"
source "$ROOT/tools/env.sh"
ev_require_lean
export PATH="$EBPF_VERIFY_LEAN_HOME/bin:$PATH"
cd "$ROOT"

FAILED=0
stage() { # name, command...
  local name="$1"; shift
  if "$@" >/tmp/bf_stage.log 2>&1; then
    echo "[PASS] $name"
  else
    echo "[FAIL] $name" >&2
    cat /tmp/bf_stage.log >&2
    FAILED=1
  fi
}

stage "lean library build"        lake build BpftimeFormal
stage "native ebpf_oracle ELF (gcc/LEAN_CC)" bash -c '
  bash tools/build_native.sh &&
  .lake/build/bin/ebpf_oracle | grep -q "14 vectors passed"'
stage "ebpf_oracle (Lean VM)"     lake env lean RunOracle.lean
stage "source AxiomAudit"         python3.11 tools/axiom_audit.py
stage "theorem coverage (every theorem audited)" bash tools/check_theorem_coverage.sh
stage "Lean axiom basis (no sorryAx)" bash -c '
  out=$(lake env lean BpftimeFormal/AxiomAudit.lean 2>&1)
  test -n "$out" && ! echo "$out" | grep -q sorryAx'
stage "axiom whitelist (no custom assumptions)" bash tools/check_axiom_whitelist.sh
stage "Mem bv_decide gate"        bash tools/run_mem_gate.sh
stage "CBMC stride triad"         bash cbmc/run_stride_cbmc.sh
stage "CBMC hash-slot triad"      bash cbmc/run_hash_slot_cbmc.sh
stage "CBMC ringbuf triad"        bash cbmc/run_ringbuf_cbmc.sh
stage "CBMC helper-contract triad"    bash cbmc/run_helper_contract_cbmc.sh
stage "herd7 weak-memory MP gate"  bash litmus/run_herd7_mp.sh

if [ "$FAILED" -ne 0 ]; then
  echo "verification gate FAILED" >&2
  exit 1
fi
echo "13/13 ebpf-verify verification stages passed"
