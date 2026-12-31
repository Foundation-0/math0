#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=4 OPENBLAS_NUM_THREADS=4
python3 -I -B verify_grothendieck.py > r4_plain.txt
python3 -I -O -B verify_grothendieck.py > r4_optimized.txt
python3 -I -B -W error verify_grothendieck.py > r4_warnings.txt
cmp r4_plain.txt r4_optimized.txt
cmp r4_plain.txt r4_warnings.txt
cat r4_plain.txt
sha256sum r4_plain.txt r4_optimized.txt r4_warnings.txt
