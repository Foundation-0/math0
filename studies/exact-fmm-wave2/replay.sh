#!/usr/bin/env bash
# Offline, single-worker reconstruction. No writes to the delivered files.
set -euo pipefail
cd "$(dirname "$0")"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 CUDA_VISIBLE_DEVICES=""
ulimit -v 1048576
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 -I -B -W error audit/portal_tables.py
cp -r data references audit *.py *.c "$tmp"
mkdir "$tmp/results" "$tmp/schemes"
for script in wave comparison lift refine compose stitch inventory; do
    python3 -I -B -W error "$tmp/$script.py" >"$tmp/$script.log"
done
for name in scan.json.gz refined.json.gz baseline.csv lifts.csv lifted.json.gz plans.json.gz stitch.json inventory.csv; do
    cmp "results/$name" "$tmp/results/$name"
done
diff -qr schemes "$tmp/schemes"
echo "PASS bytewise scheme and plan reconstruction"
if [[ -e results/verification.csv ]]; then
    cp results/verification.csv "$tmp/results/"
    python3 -I -B -W error "$tmp/score.py"
    python3 -I -B -W error "$tmp/ablate.py"
    python3 -I -B -W error "$tmp/verify_bounds.py" >"$tmp/results/ordered.txt"
    for name in scorecard.csv rows.md ablation.csv ordered.txt; do cmp "results/$name" "$tmp/results/$name"; done
fi
python3 -I -B -W error frontier_a/search.py
python3 -I -B -W error frontier_a/project.py
