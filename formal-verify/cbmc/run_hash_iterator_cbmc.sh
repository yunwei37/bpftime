#!/usr/bin/env bash
# Bounded CBMC check of the fixed-size hash map iterator invalidation
# contract, three contrasts.
#   FIXED   -> VERIFICATION SUCCESSFUL (three-state buckets, FILLED iterator)
#   BUGGY   -> VERIFICATION FAILED   (delete drops the tombstone, probe chain
#                                     truncates: reachable element lost)
#   ABLATED -> VERIFICATION FAILED   (iterator returns DELETED tombstone slots)
# Requires the locally built CBMC (local/toolchains/cbmc-cbmc-6.5.0).
set -u
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
source "$HERE/../tools/env.sh"
ev_require_cbmc
CB="$EBPF_VERIFY_CBMC_HOME/build/bin"
SRC="$HERE/hash_iterator_contract.c"
rc=0
mkdir -p "$HERE/.build"
for variant in FIXED BUGGY ABLATED; do
  echo "================ HASH_ITER_$variant ================"
  "$CB/goto-cc" -DHASH_$variant "$SRC" -o "$HERE/.build/hash_iter_$variant.gb" || { rc=1; continue; }
  out=$("$CB/cbmc" "$HERE/.build/hash_iter_$variant.gb" --function harness --unwind 16 \
      --trace 2>&1)
  echo "$out" | grep -E "VERIFICATION|Violated|hash:"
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
