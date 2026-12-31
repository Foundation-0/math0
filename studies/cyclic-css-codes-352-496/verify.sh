#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2 LEAN_NUM_THREADS=1
export OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
tmp=$(mktemp -d "$PWD/.verify.XXXXXX")
export TMPDIR="$tmp"
trap 'rm -rf -- "$tmp"' EXIT
phase=${1:-all}
case "$phase" in all|replay|python|roots|census|formal|audit) ;; *) exit 2 ;; esac
compile() {
  g++ -O3 -std=c++17 -mpopcnt -Wall -Wextra -Werror "src/$1.cpp" -o "$tmp/$1"
}
compare_result() {
  local target=$1
  shift
  "$@" > "$tmp/$target"
  cmp "results/$target" "$tmp/$target"
  echo "matched $target"
}
if [[ $phase == all || $phase == replay || $phase == roots ]]; then
  compile prove
fi
if [[ $phase == all || $phase == replay ]]; then
  compare_result construction.csv python3 -I -B src/construct.py
  compare_result comparison.csv python3 -I -B src/compare.py
  compare_result cpp.csv python3 -I -B src/replay.py "$tmp/prove"
  compare_result discovery.csv python3 -I -B src/replay.py "$tmp/prove" find
  compile neighbours
  compare_result neighbours.csv python3 -I -B src/neighbours.py "$tmp/neighbours"
  compare_result negative.csv python3 -I -B src/tamper.py "$tmp/prove"
  compare_result negative.csv python3 -I -O -B src/tamper.py "$tmp/prove"
  compare_result negative.csv python3 -I -B -W error src/tamper.py "$tmp/prove"
  python3 -I -B src/emit.py
fi
if [[ $phase == all || $phase == roots ]]; then
  compare_result roots.csv python3 -I -B src/replay.py "$tmp/prove" roots
fi
if [[ $phase == all || $phase == python ]]; then
  compare_result python.csv python3 -I -B src/oracle.py
  compare_result python.csv python3 -I -O -B src/oracle.py
  compare_result python.csv python3 -I -B -W error src/oracle.py
fi
if [[ $phase == all || $phase == census ]]; then
  compile ceiling
  compare_result ceiling.csv python3 -I -B -W error src/ceiling.py "$tmp/ceiling"
fi
if [[ $phase == all || $phase == formal ]]; then
  python3 -I -B src/emit.py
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
