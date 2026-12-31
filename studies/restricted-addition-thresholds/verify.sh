#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2 LEAN_NUM_THREADS=1
export OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
export TMPDIR="$PWD"
if [[ -f SHA256SUMS ]]; then sha256sum --strict -c SHA256SUMS; fi
scratch=$(mktemp -d "$PWD/.check.XXXXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
export TMPDIR="$scratch"
g++ -std=c++20 -O3 -Wall -Wextra -Werror src/search.cpp -o "$scratch/search"
"$scratch/search" > "$scratch/cpp.txt"
cmp evidence/search.txt "$scratch/cpp.txt"
echo 'C++ optimum matches'
check_mode() {
  local dest="$scratch/$1"
  shift
  mkdir "$dest"
  python3 "$@" src/integers.py "$dest"
  for item in search family tiles; do cmp "evidence/$item.txt" "$dest/$item.txt"; done
  echo "integers.py $* RC=0 checked search, family and tiles"
  python3 "$@" src/rationals.py "$dest/tiles.txt" "$dest/second.txt" > "$dest/sweep.txt"
  cmp "$dest/sweep.txt" "$scratch/cpp.txt"
  cmp "$dest/second.txt" "$dest/family.txt"
  echo "rationals.py $* RC=0 checked search, family and tiles"
}
check_mode plain -I -B
check_mode optimized -I -O -B
check_mode warnings -I -B -W error
if [[ "${1-}" == "--finite-only" ]]; then exit 0; fi
./verify-lean.sh
