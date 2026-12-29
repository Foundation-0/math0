#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES=""
mkdir -p receipts
function verify_modes() {
  mode="$1"
  shift
  { printf 'CUDA_VISIBLE_DEVICES="" python3 %s verify_tcount.py\n' "$*"; python3 "$@" verify_tcount.py; } >"receipts/${mode}.txt"
  tail -n 1 "receipts/${mode}.txt"
}
verify_modes isolated -I -B
verify_modes optimized -I -O -B
verify_modes warnings -I -B -W error
