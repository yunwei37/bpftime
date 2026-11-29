# Source-only toolchain resolution for the standalone ebpf-verify repository.
# Every verification gate sources this file instead of hardcoding toolchain
# paths. Override with the environment variables below; otherwise well-known
# local layouts are searched.
#
#   EBPF_VERIFY_LEAN_HOME   Lean toolchain prefix (contains bin/lake, lib/)
#   EBPF_VERIFY_CBMC_HOME   CBMC prefix (contains build/bin/cbmc)
#   EBPF_VERIFY_HERD7_HOME  root containing opam/ and opam-root/ (herdtools7)
#   EBPF_VERIFY_PYTHON      python interpreter (3.11 preferred)

: "${EBPF_VERIFY_ROOT:=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)}"

_ev_resolve() { # var, candidate...
  local _var="$1"; shift
  [ -n "${!_var:-}" ] && return 0
  local _cand
  for _cand in "$@"; do
    if [ -e "$_cand" ]; then eval "$_var=\$_cand"; return 0; fi
  done
  return 1
}

_ev_resolve EBPF_VERIFY_LEAN_HOME \
  "$EBPF_VERIFY_ROOT/.toolchains/lean-4.36.0-linux" \
  "$EBPF_VERIFY_ROOT/../toolchains/lean-4.36.0-linux" || true
_ev_resolve EBPF_VERIFY_CBMC_HOME \
  "$EBPF_VERIFY_ROOT/.toolchains/cbmc-cbmc-6.5.0" \
  "$EBPF_VERIFY_ROOT/../toolchains/cbmc-cbmc-6.5.0" || true
_ev_resolve EBPF_VERIFY_HERD7_HOME \
  "$EBPF_VERIFY_ROOT/.toolchains" \
  "$EBPF_VERIFY_ROOT/../toolchains" || true
if [ -z "${EBPF_VERIFY_PYTHON:-}" ]; then
  if command -v python3.11 >/dev/null 2>&1; then EBPF_VERIFY_PYTHON=python3.11
  else EBPF_VERIFY_PYTHON=python3; fi
fi
export EBPF_VERIFY_ROOT EBPF_VERIFY_LEAN_HOME EBPF_VERIFY_CBMC_HOME \
       EBPF_VERIFY_HERD7_HOME EBPF_VERIFY_PYTHON

ev_require_lean() {
  [ -n "${EBPF_VERIFY_LEAN_HOME:-}" ] && [ -x "$EBPF_VERIFY_LEAN_HOME/bin/lake" ] || {
    echo "FATAL: Lean toolchain not found; set EBPF_VERIFY_LEAN_HOME" >&2; exit 1; }
}
ev_require_cbmc() {
  [ -n "${EBPF_VERIFY_CBMC_HOME:-}" ] && [ -x "$EBPF_VERIFY_CBMC_HOME/build/bin/cbmc" ] || {
    echo "FATAL: CBMC not found; set EBPF_VERIFY_CBMC_HOME" >&2; exit 1; }
}
ev_require_herd7() {
  [ -n "${EBPF_VERIFY_HERD7_HOME:-}" ] && [ -d "$EBPF_VERIFY_HERD7_HOME/opam-root" ] || {
    echo "FATAL: herd7 toolchain root not found; set EBPF_VERIFY_HERD7_HOME" >&2; exit 1; }
}
