#!/usr/bin/env bash
# Bounded CBMC check of the userspace array map admission/refcount contract,
# three contrasts.
#   FIXED   -> VERIFICATION SUCCESSFUL (source-faithful guards + refcount)
#   BUGGY   -> VERIFICATION FAILED   (key bounds guard removed, OOR write)
#   ABLATED -> VERIFICATION FAILED   (refcount collapsed, free while refs live)
# Requires the locally built CBMC (local/toolchains/cbmc-cbmc-6.5.0).
set -u
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
source "$HERE/../tools/env.sh"
ev_require_cbmc
CB="$EBPF_VERIFY_CBMC_HOME/build/bin"
SRC="$HERE/array_map_contract.c"
rc=0
mkdir -p "$HERE/.build"
for variant in FIXED BUGGY ABLATED; do
  echo "================ ARRAY_MAP_$variant ================"
  "$CB/goto-cc" -DARRAY_$variant "$SRC" -o "$HERE/.build/array_$variant.gb" || { rc=1; continue; }
  out=$("$CB/cbmc" "$HERE/.build/array_$variant.gb" --function harness --unwind 16 \
      --trace 2>&1)
  echo "$out" | grep -E "VERIFICATION|Violated|array:"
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
