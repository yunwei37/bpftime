#!/usr/bin/env bash
# Bounded CBMC check of helper errno translation and tail-call reentrancy
# contracts, three contrasts across three harnesses:
#   FIXED   -> VERIFICATION SUCCESSFUL on every harness
#   BUGGY   -> VERIFICATION FAILED     (raw result leak / depth-guard leak)
#   ABLATED -> VERIFICATION FAILED     (errno fallback / depth limit removed)
# Requires the locally built CBMC (local/toolchains/cbmc-cbmc-6.5.0).
set -u
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
source "$HERE/../tools/env.sh"
ev_require_cbmc
CB="$EBPF_VERIFY_CBMC_HOME/build/bin"
SRC="$HERE/helper_errno_contract.c"
rc=0
mkdir -p "$HERE/.build"
for variant in FIXED BUGGY ABLATED; do
  "$CB/goto-cc" -DERR_$variant "$SRC" -o "$HERE/.build/errno_$variant.gb" \
      || { rc=1; continue; }
  for fn in harness_map_errno harness_tail_depth harness_tail_limit; do
    echo "================ ERR_$variant / $fn ================"
    out=$("$CB/cbmc" "$HERE/.build/errno_$variant.gb" --function "$fn" \
        --unwind 64 --trace 2>&1)
    echo "$out" | grep -E "VERIFICATION|map helper:|tail_call:|Violated"
    # Explicit verdict matrix. BUGGY keeps the depth admission check (its
    # defect is the missing guard decrement), so the limit harness stays
    # green under BUGGY and only turns red under the ABLATED build.
    case "$variant/$fn" in
      FIXED/*) want=SUCCESSFUL ;;
      BUGGY/harness_tail_limit) want=SUCCESSFUL ;;
      *) want=FAILED ;;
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
