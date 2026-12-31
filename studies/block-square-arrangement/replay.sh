#!/usr/bin/env bash
set -euo pipefail
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2 LEAN_NUM_THREADS=1
export OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 LC_ALL=C
cd "$(dirname "$0")"
export TMPDIR="$PWD"
inventory() {
  if find . \( -type l -o -name .lake -o -name __pycache__ -o -name '*.pyc' \) -print -quit | grep -q .; then
    echo 'Unexpected cache, build tree or link' >&2
    return 1
  fi
  diff -u <(cut -c67- SHA256SUMS) <(find . -type f ! -path ./SHA256SUMS -printf '%P\n' | sort)
  sha256sum --strict -c SHA256SUMS
}
inventory
./python/check.sh
./lean/check.sh
inventory
