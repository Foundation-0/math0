#!/bin/sh
# Reproduce the successful C searches without GAP or network access.
set -eu
export CUDA_VISIBLE_DEVICES=""
cd "$(dirname "$0")"
tmpdir="$(mktemp -d ./replay.XXXXXXXX)"
trap 'rm -r -- "$tmpdir"' EXIT
for prog in triples quartets haar difference; do
    gcc -O3 -march=native -std=c11 -Wall -Wextra -Werror "../$prog.c" -o "$tmpdir/$prog"
done
"$tmpdir/triples" 4 < G64_32.txt
"$tmpdir/triples" 4 < G72_43.txt
"$tmpdir/quartets" 4 3 3000000 61 72 < G72_40.txt
"$tmpdir/triples" 6 < G351_12.txt
"$tmpdir/triples" 6 < G360_120.txt
"$tmpdir/triples" 6 < G360_129.txt
"$tmpdir/haar" 7 3 40 3 50000 3 < G40_3.txt
"$tmpdir/haar" 7 3 40 11 50000 11 < G40_11.txt
"$tmpdir/difference" 95 1 11 95 500000
