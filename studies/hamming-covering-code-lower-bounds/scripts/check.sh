#!/usr/bin/env bash
set -euo pipefail
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2
cd "$(dirname "$0")/.."
bin=$(mktemp ./check.XXXXXXXX)
trap 'unlink "$bin"' EXIT
files=(data/bounds.tsv evidence/baselines.json)
printf '%s\n' 'g++ -O3 -march=native -std=c++20 -Wall -Wextra -Werror'
g++ -O3 -march=native -std=c++20 -Wall -Wextra -Werror scripts/oracle.cpp -o "$bin"
"$bin" "${files[@]}"
printf '%s\n' 'python3 -I -B'
python3 -I -B scripts/oracle.py "${files[@]}"
printf '%s\n' 'python3 -I -O -B'
python3 -I -O -B scripts/oracle.py "${files[@]}"
printf '%s\n' 'python3 -I -B -W error'
python3 -I -B -W error scripts/oracle.py "${files[@]}"
python3 -I -B -W error scripts/negative.py "$bin"
python3 -I -B -W error scripts/search.py
python3 -I -B -W error scripts/instances.py
