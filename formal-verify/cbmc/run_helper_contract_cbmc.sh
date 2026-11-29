#!/usr/bin/env bash
# Bounded CBMC check of the first-ten kernel-utils helper pointer/buffer
# contracts, three contrasts across three harnesses:
#   FIXED   -> VERIFICATION SUCCESSFUL on every harness
#   BUGGY   -> VERIFICATION FAILED     (runtime-mirrored contract defects)
#   ABLATED -> VERIFICATION FAILED     (guard removed, proving it is load
#              bearing)
# Requires the locally built CBMC (local/toolchains/cbmc-cbmc-6.5.0).
set -u
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
source "$HERE/../tools/env.sh"
ev_require_cbmc
CB="$EBPF_VERIFY_CBMC_HOME/build/bin"
SRC="$HERE/helper_contract.c"
rc=0
mkdir -p "$HERE/.build"
for variant in FIXED BUGGY ABLATED; do
  "$CB/goto-cc" -DHELPER_$variant "$SRC" -o "$HERE/.build/helper_$variant.gb" \
      || { rc=1; continue; }
  for fn in harness_probe_read harness_csum_diff harness_probe_zero; do
    echo "================ HELPER_$variant / $fn ================"
    out=$("$CB/cbmc" "$HERE/.build/helper_$variant.gb" --function "$fn" \
        --unwind 32 --trace 2>&1)
    echo "$out" | grep -E "VERIFICATION|probe_read:|csum_diff:|Violated"
    case $variant in
      FIXED) want=SUCCESSFUL ;;
      BUGGY|ABLATED) want=FAILED ;;
    esac
    if echo "$out" | grep -q "VERIFICATION $want"; then
      echo "[GATE] $variant/$fn verdict matches expected ($want)"
    else
      echo "[GATE] $variant/$fn MISMATCH: expected $want" >&2
      rc=1
    fi
  done
done
exit $rc
