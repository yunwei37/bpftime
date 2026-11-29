#!/usr/bin/env bash
# Bounded CBMC check of the ringbuf reserve admission contract, three contrasts.
#   FIXED   -> SUCCESSFUL (total-based tail check + prefilter)
#   BUGGY   -> FAILED     (payload-size tail check; A1 tail overrun)
#   ABLATED -> FAILED     (prefilter removed; A2 oversize record)
# Requires the locally built CBMC (local/toolchains/cbmc-cbmc-6.5.0).
set -u
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
source "$HERE/../tools/env.sh"
ev_require_cbmc
CB="$EBPF_VERIFY_CBMC_HOME/build/bin"
SRC="$HERE/ringbuf_contract.c"
rc=0
mkdir -p "$HERE/.build"
for variant in FIXED BUGGY ABLATED; do
  echo "================ RING_$variant ================"
  "$CB/goto-cc" -DRING_$variant "$SRC" -o "$HERE/.build/ring_$variant.gb" || { rc=1; continue; }
  out=$("$CB/cbmc" "$HERE/.build/ring_$variant.gb" --function harness --unwind 16 \
      --trace 2>&1)
  echo "$out" | grep -E "VERIFICATION|ringbuf:|Violated|size=|offset=|total="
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
