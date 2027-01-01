#!/usr/bin/env bash
set -euo pipefail
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2 PYTHONDONTWRITEBYTECODE=1 LEAN_NUM_THREADS=1
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
compile() {
    g++ -std=c++17 -O3 -mpopcnt -Wall -Wextra -Werror "src/$1.cpp" -o "$tmp/$1"
}
compare_log() {
    cmp "$tmp/$1.txt" "results/$1.txt"
    printf '%s reproduced\n' "$1"
}
if [[ ${1:-} == search ]]; then
    for program in groups coupled deep surgery; do compile "$program"; done
    "$tmp/groups" data/board.csv 300 721937 > "$tmp/groups.txt"
    compare_log groups
    "$tmp/coupled" 450000 > "$tmp/coupled.txt"
    "$tmp/coupled" 55000 9 > "$tmp/wide.txt"
    "$tmp/coupled" 3500 8 > "$tmp/lengths.txt"
    "$tmp/coupled" 8000000 7 zoom > "$tmp/zoom.txt"
    for log in coupled wide lengths zoom; do compare_log "$log"; done
    python3 -I -B src/inputs.py deep | "$tmp/deep" 6 > "$tmp/deep.txt"
    compare_log deep
    "$tmp/surgery" 65 12 < data/sweep.txt > "$tmp/surgery.txt"
    compare_log surgery
    exit 0
fi
compile certify
compile bonus
python3 -I -B src/select.py
python3 -I -B src/construct.py "$tmp/certify" > "$tmp/exact.txt"
compare_log exact
python3 -I -B src/inputs.py bonus | "$tmp/bonus" > "$tmp/bonus.txt"
compare_log bonus
python3 -I -B src/compare.py > "$tmp/comparison.txt"
compare_log comparison
python3 -I -B src/budgets.py > "$tmp/budgets.csv"
cmp "$tmp/budgets.csv" results/budgets.csv
python3 -I -B src/coverage.py > "$tmp/coverage.csv"
cmp "$tmp/coverage.csv" results/coverage.csv
python3 -I -B src/audit.py > "$tmp/audit.txt"
compare_log audit
python3 -I -B src/emit.py
echo "All Lean data and claims match the support lists and ranks."
