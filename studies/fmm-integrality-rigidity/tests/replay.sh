#!/usr/bin/env bash
# Use a scratch copy so replay cannot overwrite the comparison files.
set -euo pipefail
export OMP_THREAD_LIMIT=4 LC_ALL=C
ulimit -v 3500000
cd "$(dirname "$0")/.."
root=$PWD
work=$(mktemp -d)
trap 'python3 -I -B -c "import shutil,sys; shutil.rmtree(sys.argv[1])" "$work"' EXIT
cp -R schemes src "$work"
cd "$work"
mkdir results
g++ -std=c++20 -O3 -Wall -Wextra -fopenmp src/walk.cpp -o walk
g++ -std=c++20 -O3 -Wall -Wextra src/basis.cpp -o basis
python3 -I -B src/verify.py schemes/*.json >results/verified.jsonl
python3 -I -B src/basis.py ./basis projected
python3 -I -B src/verify.py projected/*.json >results/projections.jsonl
cmp projected/t445_2.json schemes/project444.json
cmp projected/z268_shear.json schemes/z268_shear.json
cmp projected/z277_shear.json schemes/z277_shear.json
python3 -I -B src/sweep.py ./walk endpoints 200000 >results/walk.csv
python3 -I -B src/sweep.py ./walk extra 2000000 alt444 project444 >results/extended.csv
python3 -I -B src/verify.py endpoints/*.json >results/endpoints.jsonl
python3 -I -B src/verify.py extra/*.json >results/extended_endpoints.jsonl
cmp endpoints/t444_0_tail.json schemes/walk444.json
python3 -I -B src/invariants.py schemes/q*.json >results/invariants.jsonl
python3 -I -B src/covers.py >results/covers.jsonl
python3 -I -B src/rigidity.py schemes/q444*.json >results/rigidity.jsonl
python3 -I -B src/equivalence.py >results/equivalence.json
python3 -I -B src/algebra.py schemes/z*.json >results/algebra.txt
python3 -I -B src/columns.py >results/columns.jsonl
python3 -I -B src/compat.py >results/compat.json
python3 -I -B src/lift.py 64 >results/lift.jsonl
python3 -I -B src/check_dual.py
python3 -I -B src/export.py schemes/q444.json results/Example.lean
if [[ -n "${1:-}" ]]; then
    python3 -I -B src/oblique_audit.py "$1" >results/oblique.jsonl
fi
for file in results/*; do
    cmp "$file" "$root/$file"
    echo "Matched $file"
done
