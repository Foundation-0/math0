#!/usr/bin/env bash
# Build the C/GMP checker in a temporary directory, run it three times on data.txt
# and compare every verdict stream byte for byte with the Python checker.
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
gcc -O2 -Wall -o "$work/orbit_cook" orbit_cook.c -lgmp
python3 -I -B orbit_reduced.py data.txt > "$work/py.txt"
for r in 1 2 3; do
    "$work/orbit_cook" data.txt > "$work/c.$r.txt"
    cmp "$work/py.txt" "$work/c.$r.txt"
    printf 'orbit_cook run %s ' "$r"
    sha256sum < "$work/c.$r.txt"
done
printf 'orbit_reduced     '
sha256sum < "$work/py.txt"
tail -n 1 "$work/py.txt"
echo "C_PARITY=3/3"
