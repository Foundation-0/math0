#!/usr/bin/env bash
set -euo pipefail
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2
cd "$(dirname "$0")"
out="$(mktemp -d "${TMPDIR:-.}/oblique.XXXXXXXX")"
trap 'rm -rf "$out"' EXIT
out="$(cd "$out" && pwd)"
export TMPDIR="$out"
g++ -std=c++17 -O3 -Wall -Wextra -Werror src/oblique.cpp -o "$out/search"
python3 -I -B src/oblique.py "$out/original"
"$out/search" "$out/original" "$out/balanced" "$out/projected" > "$out/log"
cmp "$out/log" results/oblique_search.txt
cmp "$out/projected" seeds/oblique.fac
python3 -I -B src/oblique.py "$out/balanced" "$out"
cmp "$out/Oblique.lean" lean/Oblique.lean
cmp "$out/9x11x11_m702_Q.json" peer_contributions/oblique/dense/9x11x11_m702_Q.json
file=9x11x11_m702_dyadic.json.gz
gzip -dc "$out/$file" > "$out/regenerated"
gzip -dc "peer_contributions/oblique/schemes_classic_le16/$file" | cmp "$out/regenerated" -
python3 -I -B tests/oblique_witnesses.py
python3 -I -B tests/oblique_verify.py > "$out/checks"
cmp "$out/checks" results/oblique_checks.txt
cat "$out/checks"
