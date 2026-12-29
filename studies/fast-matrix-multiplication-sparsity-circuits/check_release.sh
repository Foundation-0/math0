#!/bin/sh
set -eu
cd "$(dirname "$0")"
scratch=$(mktemp -d .parity.XXXXXXXX)
trap 'rm -rf "$scratch"' EXIT
export TMPDIR="$PWD/$scratch"
sha256sum --check --quiet SHA256SUMS
python3 -I -B run_r4_all.py > "$scratch/normal" &
normal=$!
python3 -I -O -B run_r4_all.py > "$scratch/optimized" &
optimized=$!
python3 -I -B -W error run_r4_all.py > "$scratch/strict" &
strict=$!
wait "$normal"
wait "$optimized"
wait "$strict"
for mode in normal optimized strict
do
    cmp R4.txt "$scratch/$mode"
done
cat R4.txt
python3 -I -B -W error search/audit.py
lean --version | grep -F 'version 4.37.1,'
lean -DwarningAsError=true lean/FastMatMulCert.lean
printf '%s\n' 'Checksums, three receipts and proof compilation agree.'
