#!/bin/sh
set -eu
cd "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=1
tmp=$(mktemp -d ./run.XXXXXXXX)
trap 'rm -f "$tmp/search" "$tmp/search.csv"; rmdir "$tmp"' EXIT
g++ -Wall -Wextra -std=c++20 -O3 -march=native search.cpp -o "$tmp/search" -lgmpxx -lgmp
python3 -I -B - <<'PY' | "$tmp/search" > "$tmp/search.csv"
import json
from pathlib import Path
for n in range(1,46):
    d = json.loads(Path(f'../results/maxdet/{n}.json').read_text())
    print(d['n'], d['det'], *d['matrix'])
PY
mv "$tmp/search.csv" search.csv
