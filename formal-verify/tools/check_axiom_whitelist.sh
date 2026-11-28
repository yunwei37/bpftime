#!/usr/bin/env bash
# Axiom-basis whitelist gate.
#
# The "no sorryAx" check alone cannot catch a hand-written `axiom foo` (an
# unproven assumption does not contain the token sorryAx). This gate instead
# enumerates every axiom name actually used by the audited theorems and asserts
# the set is a subset of Lean's three standard axioms. Any custom/opaque
# assumption fails the build.
set -u
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$HERE/.." && pwd)"
source "$ROOT/tools/env.sh"
ev_require_lean
export PATH="$EBPF_VERIFY_LEAN_HOME/bin:$PATH"
cd "$ROOT"

names="$(lake env lean BpftimeFormal/AxiomAudit.lean 2>&1 \
  | grep -oE '\[[^]]*\]' | tr -d '[]' | tr ',' '\n' \
  | sed 's/^ *//;s/ *$//' | sort -u)"

custom="$(echo "$names" | grep -vE '^(propext|Classical.choice|Quot.sound)$' || true)"
if [ -z "$custom" ]; then
  echo "[coverage] axiom basis restricted to {propext, Classical.choice, Quot.sound}"
  exit 0
else
  echo "[coverage] NON-STANDARD AXIOMS (unproven assumptions) detected:" >&2
  echo "$custom" >&2
  exit 1
fi
