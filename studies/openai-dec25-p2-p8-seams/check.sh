#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
v=verify_p2_p8_seams.py
python3 -I -B "$v" > "$tmp/base" 2>"$tmp/base.err"
python3 -I -O -B "$v" > "$tmp/optimized" 2>"$tmp/optimized.err"
python3 -I -B -W error "$v" > "$tmp/warnings" 2>"$tmp/warnings.err"
for stem in base optimized warnings; do
  test ! -s "$tmp/$stem.err"
  cmp "$tmp/$stem" receipt.json
  echo "$stem matches receipt.json with empty stderr"
done
sha256sum receipt.json
if [[ $# -gt 0 || -d ../../raw_t0/dec25_tex ]]; then
  python3 -I -B extract.py "$@" > "$tmp/raw"
  cmp "$tmp/raw" source_lines.txt
  echo 'Both full TeX digests and every extract match'
fi
