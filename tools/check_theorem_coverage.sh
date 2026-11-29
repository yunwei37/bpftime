#!/usr/bin/env bash
# Coverage-completeness gate: EVERY theorem declared in the BpftimeFormal
# library must be referenced by a `#print axioms` line in AxiomAudit.lean.
#
# This makes the "no sorryAx" claim mechanically total: a new theorem cannot
# silently escape the axiom audit. Exits non-zero if any theorem is uncovered.
set -u
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$HERE/.." && pwd)"
SRC="$ROOT/BpftimeFormal"

grep -rhoE '^[[:space:]]*theorem [A-Za-z0-9_]+' "$SRC"/*.lean \
  | grep -v AxiomAudit | sed -E 's/.*theorem //' | sort -u > /tmp/bf_thms.txt
grep -oE '#print axioms [A-Za-z0-9_]+' "$SRC/AxiomAudit.lean" \
  | awk '{print $3}' | sort -u > /tmp/bf_audited.txt

missing="$(comm -23 /tmp/bf_thms.txt /tmp/bf_audited.txt)"
n_thm="$(wc -l < /tmp/bf_thms.txt)"
if [ -z "$missing" ]; then
  echo "[coverage] all $n_thm theorems are covered by #print axioms"
  exit 0
else
  echo "[coverage] UNAUDITED THEOREMS:" >&2
  echo "$missing" >&2
  exit 1
fi
