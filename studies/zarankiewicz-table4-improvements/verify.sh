#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
export TMPDIR
TMPDIR=$(mktemp -d "$PWD/.verify.XXXXXXXX")
trap 'rm -rf -- "$TMPDIR"' EXIT
g++ -O3 -std=c++20 -Wall -Wextra -Werror search.cpp -o "$TMPDIR/search"
"$TMPDIR/search" > "$TMPDIR/matrices"
cmp witnesses.dat "$TMPDIR/matrices"
echo 'C++ output matches witnesses.dat'
for source in oracle_a.py oracle_b.py; do
  echo "$source"
  python3 -I -B "$source" | tee "$TMPDIR/normal"
  python3 -I -O -B "$source" > "$TMPDIR/optimized"
  python3 -I -B -W error "$source" > "$TMPDIR/strict"
  cmp "$TMPDIR/normal" "$TMPDIR/optimized"
  cmp "$TMPDIR/normal" "$TMPDIR/strict"
  echo 'RC=0 and identical output for -I -B, -I -O -B, -I -B -W error'
done
# Mutate both copies of the first column. Its weight stays four and
# the new column overloads a triple, so a file comparison cannot catch it.
mkdir "$TMPDIR/lean"
sed '1s/^6 20 15 /6 20 23 /' witnesses.dat > "$TMPDIR/witnesses.dat"
sed 's/^def a20 : L := \[15,/def a20 : L := [23,/' lean/Blitz.lean > "$TMPDIR/lean/Blitz.lean"
for source in oracle_a.py oracle_b.py; do
  cp "$source" "$TMPDIR/"
  if python3 -I -O -B "$TMPDIR/$source" > "$TMPDIR/bad" 2>&1; then
    echo "Failed to reject corruption in $source" >&2
    exit 1
  fi
  grep -Eq 'ValueError: forbidden rectangle|ArithmeticError: failed lower bound' "$TMPDIR/bad"
  echo "$source rejected a same-weight corrupt witness"
done
