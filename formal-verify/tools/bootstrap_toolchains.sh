#!/usr/bin/env bash
# Optional helper: fetch public upstream toolchain builds into .toolchains/.
# Lean uses the official lean4 release tarball; CBMC builds from the upstream
# tag; herd7 comes from the public herdtools7 opam package. Each phase is
# independent and skips itself when the target already exists.
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$HERE/.." && pwd)"
TC="$ROOT/.toolchains"
mkdir -p "$TC"

if [ ! -x "$TC/lean-4.36.0-linux/bin/lake" ]; then
  tmp="$(mktemp -d)"
  curl -fL "https://github.com/leanprover/lean4/releases/download/v4.36.0/lean-4.36.0-linux.tar.zst" -o "$tmp/lean.tar.zst"
  mkdir -p "$TC/lean-4.36.0-linux"
  tar --use-compress-program=unzstd -xf "$tmp/lean.tar.zst" -C "$TC/lean-4.36.0-linux" --strip-components=1
  rm -rf "$tmp"
fi

if [ ! -x "$TC/cbmc-cbmc-6.5.0/build/bin/cbmc" ]; then
  tmp="$(mktemp -d)"
  git clone --depth 1 --branch cbmc-6.5.0 https://github.com/diffblue/cbmc.git "$tmp/cbmc"
  cmake -S "$tmp/cbmc" -B "$tmp/build" -DCMAKE_BUILD_TYPE=Release
  cmake --build "$tmp/build" -j "$(nproc)"
  mkdir -p "$TC/cbmc-cbmc-6.5.0"
  cp -a "$tmp/build" "$TC/cbmc-cbmc-6.5.0/build"
  rm -rf "$tmp"
fi

if [ ! -d "$TC/opam-root" ]; then
  if ! command -v opam >/dev/null 2>&1; then
    echo "opam is required for the herd7 phase; install opam then re-run" >&2
    exit 1
  fi
  OPAMROOT="$TC/opam-root" opam switch create 4.14.2 --yes
  OPAMROOT="$TC/opam-root" opam install -y herdtools7.7.58
fi

echo "toolchains ready under $TC"
