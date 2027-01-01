#!/usr/bin/env bash
# Run from any directory. Temporary files stay beside this tree.
set -euo pipefail
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2
cd -- "$(dirname -- "$0")"
mode=${1:-full}
case "$mode" in
    quick|formal|full|schema) ;;
    *) echo 'Expected quick, formal, full or schema.' >&2; exit 2 ;;
esac
scratch=$(mktemp -d "$PWD/../replay.XXXXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
export TMPDIR="$scratch" XDG_CACHE_HOME="$scratch/cache"
sha256sum --quiet -c SHA256SUMS
# The four large product JSONs are generated in an isolated copy, not tracked.
# Preserve their original content hashes as separate acceptance tests.
if [[ "$mode" != formal ]]; then
    cp -R . "$scratch/study"
    cd "$scratch/study"
    python3 -I -B src/python/products.py --write > "$scratch/products.jsonl"
    diff -u results/products.jsonl "$scratch/products.jsonl"
    sha256sum --quiet -c GENERATED_SHA256SUMS
fi
if [[ "$mode" == schema ]]; then
    python3 -B tests/schema.py > "$scratch/schema.txt"
    diff -u results/schema.txt "$scratch/schema.txt"
    exit
fi

formal() {
    cp -R lean "$scratch/lean"
    (
      cd "$scratch/lean"
      lake build --wfail
      for module in Pairs Twists Products Portal; do
          lake env "$HOME/.local/bin/leanchecker" --fresh -v "$module"
      done
    )
}
if [[ "$mode" == formal ]]; then formal; exit; fi

check_output() {
    local result="$1"
    shift
    "$@" > "$scratch/out"
    diff -u "results/$result" "$scratch/out"
    echo "Verified $result"
}

compile() {
    g++ -std=c++17 -O3 -Wall -Wextra -Werror -mpopcnt "src/cpp/$1.cpp" -o "$scratch/$1"
}
for file in portal_audit portal_maps portal_catalog; do
    check_output "$file.json" python3 -I -B "src/python/$file.py"
done
check_output replay.jsonl python3 -I -B src/python/replay.py
check_output codes.csv python3 -I -B src/python/summary.py
check_output rank_defect.txt python3 -I -B src/python/rank_defect.py
check_output products.jsonl python3 -I -B src/python/products.py
check_output search_audit.jsonl python3 -I -B src/python/search_audit.py
check_output tamper.txt python3 -I -B tests/tamper.py
python3 -I -B src/python/optimal.py
python3 -I -B src/python/search_witness.py
python3 -I -B src/python/search_witness6.py
for f in lean_witnesses lean_products search_lean; do
    python3 -I -B "src/python/$f.py"
done
python3 -I -B tests/oracle.py "$scratch"
for name in search orbits search_cofactors; do compile "$name"; done
check_output search.jsonl "$scratch/search"
check_output orbits.txt "$scratch/orbits"
check_output search_cofactors.jsonl "$scratch/search_cofactors"
check_output search_cofactor_403.json "$scratch/search_cofactors" 8 403 0 59 66 299 330 333 176 395 96
if [[ "$mode" == quick ]]; then
    echo 'Quick checks passed. The exhaustive exclusions and formal replay were skipped.'
    exit
fi

for name in distance search_distance opposite layers defect; do compile "$name"; done
check_output distance.txt python3 -I -B src/python/replay.py --exact "$scratch/distance"
python3 -I -B src/python/search_witness.py --exact "$scratch/search_distance"
python3 -I -B src/python/search_witness6.py --exact "$scratch/search_distance"
python3 -I -B - <<'PY' > "$scratch/rows"
import json
c=json.load(open('data/codes/6448-1616-26.json'))
print(c['n'],c['k'],8,403,c['distance']['d'])
for side in 'XZ':
    for r in c['checks'][side]:
        print(*r)
PY
check_output opposite.txt "$scratch/opposite" < "$scratch/rows"
for f in 3 4 5; do
    check_output "defect$((31*f)).txt" "$scratch/defect" "$f"
done
check_output layers.txt "$scratch/layers"
formal
sha256sum --quiet -c SHA256SUMS
sha256sum --quiet -c GENERATED_SHA256SUMS
echo 'All exact and formal checks passed.'
