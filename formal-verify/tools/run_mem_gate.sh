#!/usr/bin/env bash
# Positive/negative gate for the Mem page-boundary bv_decide package.
#   positive module BpftimeFormal/Mem.lean      -> must compile (proofs hold)
#   negative   negative/MemPageNegative.lean    -> must be REJECTED (bv_decide
#                                                  reports a counterexample)
# Exits 0 only when both expectations are met.
set -u
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$HERE/.." && pwd)"
source "$ROOT/tools/env.sh"
ev_require_lean
export PATH="$EBPF_VERIFY_LEAN_HOME/bin:$PATH"
rc=0

echo "================ POSITIVE (expect success) ================"
if lake env lean "$ROOT/BpftimeFormal/Mem.lean" >/tmp/mem_pos.log 2>&1; then
  echo "[GATE] positive Mem proofs accepted"
else
  echo "[GATE] positive Mem FAILED unexpectedly" >&2
  cat /tmp/mem_pos.log >&2
  rc=1
fi

echo "================ NEGATIVE (expect bv_decide counterexample) ================"
if lake env lean "$ROOT/negative/MemPageNegative.lean" >/tmp/mem_neg.log 2>&1; then
  echo "[GATE] negative control SUCCEEDED — clamp is not load-bearing!" >&2
  rc=1
else
  if grep -q "counterexample" /tmp/mem_neg.log; then
    echo "[GATE] negative control rejected with a bv_decide counterexample"
    grep "counterexample" -A2 /tmp/mem_neg.log
  else
    echo "[GATE] negative failed for the wrong reason (not a counterexample):" >&2
    cat /tmp/mem_neg.log >&2
    rc=1
  fi
fi

exit $rc
