#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2 LEAN_NUM_THREADS=1
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
phase=${1:-all}
case "$phase" in all|replay|python|formal|audit) ;; *) exit 2 ;; esac
compare_result() {
  local target=$1
  shift
  "$@" > "$tmp/$target"
  cmp "results/$target" "$tmp/$target"
  echo "matched $target"
}
compare_result construction.csv python3 -I -B src/construct.py
compare_result comparison.csv python3 -I -B src/compare.py
compare_result ceilings.txt python3 -I -B src/ceilings.py
compare_result export.txt python3 -I -B src/export.py "$tmp/challenge-codes.zip"
python3 -I -B src/emit.py
if [[ $phase == all || $phase == replay ]]; then
  g++ -std=c++17 -O3 -mpopcnt -Wall -Wextra -Werror src/prove.cpp -o "$tmp/prove"
  compare_result cpp.csv python3 -I -B src/replay.py "$tmp/prove"
  compare_result discovery.csv python3 -I -B src/replay.py "$tmp/prove" find
  compare_result negative.csv python3 -I -B src/tamper.py "$tmp/prove"
  compare_result negative.csv python3 -I -O -B src/tamper.py "$tmp/prove"
  compare_result negative.csv python3 -I -B -W error src/tamper.py "$tmp/prove"
fi
if [[ $phase == all || $phase == python ]]; then
  compare_result python.csv python3 -I -B src/oracle.py
  compare_result python.csv python3 -I -O -B src/oracle.py
  compare_result python.csv python3 -I -B -W error src/oracle.py
fi
if [[ $phase == all || $phase == formal ]]; then
  (
    cd lean
    test "$(cat lean-toolchain)" = leanprover/lean4:v4.37.1
    lean --version | grep 'version 4.37.1,'
    lake build --wfail 2>&1 | tee "$tmp/build.log"
    lake env "$HOME/.local/bin/leanchecker" --fresh -v CyclicChecks
  )
  compare_result axioms.csv python3 -I -B src/axioms.py "$tmp/build.log"
fi
compare_result audit.txt python3 -I -B src/audit.py
