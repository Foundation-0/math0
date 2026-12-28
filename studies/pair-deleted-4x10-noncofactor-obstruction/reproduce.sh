#!/usr/bin/env bash
# Rebuild codes, rerun the searches (each capped), re-derive the certificate, rebuild Lean.
set -euo pipefail
cd "$(dirname "$0")"
export OMP_NUM_THREADS=2 PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES=""
python3 -I -B py/build_codes.py
g++ -std=c++17 -O3 -Wall -Wextra -Werror -o cpp/isd cpp/isd.cpp
# args: code sector blocks(0=all) iters seed seconds pmax
./cpp/isd data/code_P61.txt Z 0 100000 5 55 2 > results/isd_P61_Z_full.txt
./cpp/isd data/code_P61.txt X 0 100000 11 45 2 > results/isd_P61_X_full.txt
./cpp/isd data/code_P61.txt Z 5 200 1 60 3 > results/isd_P61_Z_s5.txt
./cpp/isd data/code_P61.txt Z 6 40 2 100 3 > results/isd_P61_Z_s6.txt
./cpp/isd data/code_P127.txt Z 5 100 1 100 3 > results/isd_P127_Z_s5.txt
./cpp/isd data/code_P127.txt Z 6 200 3 110 2 > results/isd_P127_Z_s6.txt
./cpp/isd data/code_P127.txt Z 0 1000000 7 110 2 > results/isd_P127_Z_full.txt
python3 -I -B py/certify.py 61
(cd lean && lake build && lake env leanchecker --fresh -v Dist.Witness61)
