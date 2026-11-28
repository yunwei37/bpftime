#!/usr/bin/env bash
# Bounded CBMC check of the hash lookup slot-pool contract, three contrasts.
#   FIXED   -> SUCCESSFUL (8-slot rotating pool, disjoint in window, in range)
#   BUGGY   -> FAILED     (single buffer, lookups alias slot 0)
#   ABLATED -> FAILED     (modulo removed, slot index escapes pool range)
# Requires the locally built CBMC (local/toolchains/cbmc-cbmc-6.5.0).
set -u
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
source "$HERE/../tools/env.sh"
ev_require_cbmc
CB="$EBPF_VERIFY_CBMC_HOME/build/bin"
SRC="$HERE/hash_slot_contract.c"
rc=0
mkdir -p "$HERE/.build"
for variant in FIXED BUGGY ABLATED; do
  echo "================ POOL_$variant ================"
  "$CB/goto-cc" -DPOOL_$variant "$SRC" -o "$HERE/.build/hash_$variant.gb" || { rc=1; continue; }
  out=$("$CB/cbmc" "$HERE/.build/hash_$variant.gb" --function harness --unwind 32 \
      --trace 2>&1)
  echo "$out" | grep -E "VERIFICATION|hash:|Violated|i=|j=|k="
  case $variant in
    FIXED)   want=SUCCESSFUL ;;
    BUGGY|ABLATED) want=FAILED ;;
  esac
  if echo "$out" | grep -q "VERIFICATION $want"; then
    echo "[GATE] $variant verdict matches expected ($want)"
  else
    echo "[GATE] $variant MISMATCH: expected $want" >&2
    rc=1
  fi
done
exit $rc
