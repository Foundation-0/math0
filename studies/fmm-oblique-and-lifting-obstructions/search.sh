#!/usr/bin/env bash
# Run all selected searches from the original compressed, reduced and wire inputs.
set -euo pipefail
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2
cd "$(dirname "$0")"
work=$(mktemp -d "${TMPDIR:-.}/walk.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
export TMPDIR=$(cd "$work" && pwd)
mkdir -p "$work"/{seeds,raw,alt,final,input,peer,rect}
python3 -I -B src/strip.py "$work/seeds" > "$work/seeds.txt"
cmp results/seeds.txt "$work/seeds.txt"
for src in "$work"/seeds/*.fac; do cmp "$src" seeds/"${src##*/}"; done
for exe in search alternate reduce; do
    g++ -std=c++17 -O3 -Wall -Wextra -Werror "src/$exe.cpp" -o "$work/$exe"
done
"$work/search" "$work/raw" 6000 skew20 skew22 sym30 sym32 fsym oblique c3 f444 atgl m345 m445 m233 m234 m244 m333 m334 m344 m444 f244 f333 f344 path47 q444 f445 >"$work/walk.txt"
"$work/alternate" "$work/alt" 12 "$work"/raw/{sym30,sym32,fsym,skew20,skew22,f445,oblique,c3,f444}.slp >"$work/alternating.txt"
"$work/alternate" "$work/final" 80 "$work"/alt/{sym30,oblique}.slp >"$work/polish.txt"
for shape in f445 f444 sym32 fsym skew20 skew22; do
    cp "$work/alt/$shape.slp" "$work/final/"
done
python3 -I -B src/reduced.py decode "$work/input" seeds/rectangles/*.json
"$work/reduce" "$work/rect" 2400 "$work/input/"*.slp >"$work/rectangular.txt"
for path in "$work"/rect/*.slp; do cp "$path" "$work/final/rect${path##*/}"; done
diff -r circuits "$work/final"
python3 -I -B tests/exact.py --intermediates "$work/raw" "$work/alt"
python3 -I -B src/reduced.py encode "$work/peer" "$work"/final/rect*.slp
diff -r peer_contributions/rectangles/schemes/results/addition_reduced_ZT "$work/peer"
for name in walk alternating polish rectangular; do
    cmp "$work/$name.txt" "results/$name.txt"
done
echo "Reproduced walks, circuits and both reduced entries"
