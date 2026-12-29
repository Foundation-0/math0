#!/usr/bin/env bash
# Rebuild in a disposable child directory so recorded measurements stay intact.
set -euo pipefail
cd -- "$(dirname -- "$0")"
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
ulimit -v 1310720
if [[ -f SHA256SUMS ]]; then sha256sum --check --quiet SHA256SUMS; fi
root="$PWD"
scratch=$(mktemp -d "$root/replay.XXXXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
export TMPDIR="$scratch"
cp -- *.py *.c run_r4.sh "$scratch/"
cd -- "$scratch"
mkdir cert receipts
flags=(-std=c11 -O3 -march=native -Wall -Wextra -Werror -Wpedantic)
gcc "${flags[@]}" laver_engine.c -o laver_engine
gcc "${flags[@]}" tower_extension.c -o tower32
python3 -I -B -W error measured.py ./laver_engine 28
python3 -I -B -W error measured.py ./tower32
for f in cert/*; do cmp "$f" "$root/$f"; done
for f in "$root"/cert/*; do cmp "$f" "cert/${f##*/}"; done
./run_r4.sh verify_laver_limit.py verify_logic.py verify_extended.py verify_tower.py
for f in receipts/*.txt; do cmp "$f" "$root/$f"; done
echo 'PASS CPU regeneration, all certificates and 12 Python outputs byte-identical'
