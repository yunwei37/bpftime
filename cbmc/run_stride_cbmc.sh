#!/usr/bin/env bash
# Bounded CBMC check of the array-map stride contract, three contrasts.
#   FIXED   -> VERIFICATION SUCCESSFUL (user layout == kernel 8-byte stride)
#   BUGGY   -> VERIFICATION FAILED   (packed key*value_size, counterexample)
#   ABLATED -> VERIFICATION FAILED   (stride constant collapsed to 1)
# Requires the locally built CBMC (local/toolchains/cbmc-cbmc-6.5.0).
set -u
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
source "$HERE/../tools/env.sh"
ev_require_cbmc
CB="$EBPF_VERIFY_CBMC_HOME/build/bin"
SRC="$HERE/stride_contract.c"
rc=0
mkdir -p "$HERE/.build"
for variant in FIXED BUGGY ABLATED; do
  echo "================ STRIDE_$variant ================"
  "$CB/goto-cc" -DSTRIDE_$variant "$SRC" -o "$HERE/.build/$variant.gb" || { rc=1; continue; }
  out=$("$CB/cbmc" "$HERE/.build/$variant.gb" --function harness --unwind 16 \
      --trace 2>&1)
  echo "$out" | grep -E "VERIFICATION|stride:|Violated|value_size=|key=|koff=|uoff="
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
