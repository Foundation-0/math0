#!/usr/bin/env bash
# Run from any directory. All compiler products are temporary.
set -euo pipefail
cd "$(dirname "$0")/.."
export OMP_NUM_THREADS=2 CUDA_VISIBLE_DEVICES="" LEAN_NUM_THREADS=1
tmp=$(mktemp -d "$PWD/.replay.XXXXXXXX")
trap 'rm -rf -- "$tmp"' EXIT
export TMPDIR="$tmp"
build() {
  g++ -O3 -march=native -std=c++17 -Wall -Wextra -Werror "src/$1.cpp" -o "$tmp/$1"
}
if [[ ${1:-} == search ]]; then
  build groups
  build lifts
  "$tmp/groups" data/board.csv 1500 2701 > "$tmp/groups.txt"
  cmp "$tmp/groups.txt" results/groups.txt
  {
    for p in 18 19 17 16 15 14 13; do "$tmp/lifts" data/base8.txt "$p" 10 150000 314159; done
    for p in 12 13 11 10 9; do "$tmp/lifts" data/base12.txt "$p" 9 10000 314159; done
    for p in 19 18 17 16; do "$tmp/lifts" data/base8.txt "$p" 10 3000000 101; done
  } > "$tmp/lifts.txt"
  cmp "$tmp/lifts.txt" results/lifts.txt
  echo "Search logs reproduced."
  exit 0
fi
build certify
build shorten
python3 -I -B src/shorten.py "$tmp/shorten" > "$tmp/census.txt"
python3 -I -B src/construct.py "$tmp/certify" > "$tmp/cpp.txt"
python3 -I -B src/compare.py > "$tmp/board.txt"
for name in census cpp board; do cmp "results/$name.txt" "$tmp/$name.txt"; done
python3 -I -B src/emit.py
echo "Census, matrices, witnesses, C++ exclusions, board and Lean inputs reproduced."
