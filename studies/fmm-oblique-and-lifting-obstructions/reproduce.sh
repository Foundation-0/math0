#!/usr/bin/env bash
set -euo pipefail
ulimit -c 0
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2 LC_ALL=C
cd "$(dirname "$0")"
case "${1:-}" in
    ""|--arithmetic) ;;
    *) echo 'Usage: ./reproduce.sh [--arithmetic]' >&2; exit 2;;
esac
sha256sum -c SHA256SUMS
tmp=$(mktemp -d "$PWD/.replay.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
export TMPDIR="$tmp" XDG_CACHE_HOME="$tmp/cache"
mkdir -p "$XDG_CACHE_HOME"
g++ -std=c++17 -O3 -Wall -Wextra -Werror tests/basis.cpp -o "$tmp/basis"
"$tmp/basis" circuits/*.slp | tee "$tmp/basis.txt"
cmp "$tmp/basis.txt" results/basis.txt
python3 -I -B tests/exact.py | tee "$tmp/tamper.txt"
cmp "$tmp/tamper.txt" results/tamper.txt
python3 -I -B tests/summary.py > "$tmp/summary.txt"
cmp "$tmp/summary.txt" results/summary.txt
python3 -I -B src/portal_binary.py seeds/445.exp
./oblique.sh
./search.sh
./lift.sh
if [[ "${1:-}" != --arithmetic ]]; then ./tests/proofs.sh; fi
echo 'All requested replay checks passed.'
