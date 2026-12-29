#!/bin/sh
# Run in the project root. Compare fresh logs without changing any saved record.
set -eu
tmp=$(mktemp -d ./lifts/replay.XXXXXXXX)
trap 'find "$tmp" -maxdepth 1 -type f -delete && rmdir "$tmp"' EXIT
export TMPDIR="$PWD/$tmp"
for p in dense small triangle refine offsets; do
    g++ -std=c++17 -Wall -Wextra -Werror -O3 -march=native "lifts/$p.cpp" -o "$tmp/$p"
done
python3 -I -B lifts/targets.py > "$tmp/targets"
python3 -I -B lifts/signatures.py > "$tmp/signatures.csv"
"$tmp/small" > "$tmp/small.csv"
"$tmp/triangle" 1300000 > "$tmp/triangle.csv"
"$tmp/refine" < lifts/selected.txt > "$tmp/refine.csv"
"$tmp/offsets" 580000 > "$tmp/offsets.csv"
"$tmp/offsets" 150000 extended > "$tmp/extended.csv"
"$tmp/offsets" 2200000 selected subset < lifts/near.txt > "$tmp/near.csv"
"$tmp/dense" < "$tmp/targets" > "$tmp/dense.csv"
for p in dense small triangle refine offsets extended near signatures; do
    cmp "$tmp/$p.csv" "lifts/$p.csv"
done
python3 -I -B -W error lifts/check.py
