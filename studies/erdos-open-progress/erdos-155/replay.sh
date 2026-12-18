#!/usr/bin/env bash
# Replay the exact checks for Erdős #155 from this directory.
#   ./replay.sh            both oracle pairs, the translation search and two independent
#                          searches for the m = 5, 6 endpoint windows; every Python program
#                          under -I -B, -I -O -B and -I -B -W error (about fifteen minutes)
#   ./replay.sh --lean     also build and fresh-replay the Lean files (lean/check.sh)
set -euo pipefail
cd -- "$(dirname -- "$0")"
export PYTHONDONTWRITEBYTECODE=1
lean=0
for arg in "$@"; do
  case "$arg" in
    --lean) lean=1 ;;
    *) echo "unknown option $arg" >&2; exit 2 ;;
  esac
done
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
modes=("-I -B" "-I -O -B" "-I -B -W error")
mkdir -p logs

timeout -k 5 60 gcc -std=c11 -O2 -Wall -Wextra -Werror -o "$tmp/endpoint_a" endpoint/oracle_a.c
timeout -k 5 60 g++ -std=c++17 -O2 -Wall -Wextra -Werror -pedantic -o "$tmp/cyclic_a" cyclic/oracle_a.cpp
timeout -k 5 60 g++ -std=c++17 -O2 -Wall -Wextra -Werror -pedantic -o "$tmp/block" translation/block.cpp

# run NAME DIR REFERENCE PYTHON-ARGS... : three modes, each byte-identical to REFERENCE
run() {
  local name=$1 dir=$2 ref=$3; shift 3
  local i=0
  for mode in "${modes[@]}"; do
    i=$((i+1))
    # shellcheck disable=SC2086
    (cd "$dir" && timeout -k 5 900 python3 $mode "$@") > "$tmp/$name.$i" 2> "$tmp/$name.$i.err"
    if [ -s "$tmp/$name.$i.err" ]; then cat "$tmp/$name.$i.err" >&2; exit 1; fi
    cmp "$ref" "$tmp/$name.$i"
    echo "$name [python3 $mode] matches $(basename "$ref")"
  done
}

{
  (cd endpoint && timeout -k 5 300 "$tmp/endpoint_a" claims.txt) > logs/endpoint.txt
  run endpoint endpoint logs/endpoint.txt oracle_b.py claims.txt

  (cd cyclic && timeout -k 5 300 "$tmp/cyclic_a" sets.txt claims.txt) > logs/cyclic.txt
  run cyclic cyclic logs/cyclic.txt oracle_b.py sets.txt claims.txt

  i=0
  for mode in "${modes[@]}"; do
    i=$((i+1)); mkdir "$tmp/gen$i"
    # shellcheck disable=SC2086
    (cd "$tmp/gen$i" && timeout -k 5 300 python3 $mode "$OLDPWD/cyclic/make_inputs.py") > "$tmp/gen$i/sets.txt"
    cmp cyclic/sets.txt "$tmp/gen$i/sets.txt"
    cmp cyclic/construction.txt "$tmp/gen$i/construction.txt"
    echo "make_inputs [python3 $mode] reproduces sets.txt and construction.txt"
  done

  (cd translation && timeout -k 5 300 "$tmp/block" test.txt) > logs/translation.txt
  run translation translation logs/translation.txt moves.py test.txt

  i=0
  for mode in "${modes[@]}"; do
    i=$((i+1))
    # shellcheck disable=SC2086
    timeout -k 5 60 python3 $mode audit.py > "$tmp/audit.$i"
    cmp "$tmp/audit.1" "$tmp/audit.$i"
  done
  cp "$tmp/audit.1" logs/audit.txt
  echo "audit [3 modes] identical"

  tail -1 logs/endpoint.txt
  tail -1 logs/cyclic.txt
  grep '^T13 ' logs/translation.txt
  grep '^CORE_FLOATS' logs/audit.txt
  if find . -name __pycache__ -o -name '*.pyc' | grep -q .; then echo 'PYCACHE found' >&2; exit 1; fi
  sha256sum logs/endpoint.txt logs/cyclic.txt logs/translation.txt
  echo 'R4_PARITY=3/3'
} 2>&1 | tee logs/replay.txt

# Two independent searches for the m = 5, 6 rows (by monotonicity, infeasibility at the starting
# width covers every smaller width). local_gap.c builds all of P and then all of Q;
# local_gap2.cpp and local_gap2.py build P and Q level by level. The width w_6 of the
# unconstrained m = 6 search (mixed = 0) has only the first search.
timeout -k 5 60 gcc -std=c11 -O2 -Wall -Wextra -Werror -o "$tmp/local_gap" endpoint/local_gap.c
timeout -k 5 60 g++ -std=c++17 -O2 -Wall -Wextra -Werror -pedantic -o "$tmp/local_gap2" endpoint/local_gap2.cpp
for args in "5 1 30" "5 0 30" "6 1 50" "6 0 50"; do
  # shellcheck disable=SC2086
  timeout -k 5 600 "$tmp/local_gap" $args 2>&1
done | tee logs/local_gap.txt
for args in "5 1 35 36" "5 0 33 34" "6 1 51 52"; do
  # shellcheck disable=SC2086
  timeout -k 5 900 "$tmp/local_gap2" $args
done | tee logs/local_gap2.txt
i=0
for mode in "${modes[@]}"; do
  i=$((i+1))
  # shellcheck disable=SC2086
  (cd endpoint && timeout -k 5 900 python3 $mode local_gap2.py 5 1 35 36) > "$tmp/lg2py.$i" 2> "$tmp/lg2py.$i.err"
  if [ -s "$tmp/lg2py.$i.err" ]; then cat "$tmp/lg2py.$i.err" >&2; exit 1; fi
  cmp "$tmp/lg2py.1" "$tmp/lg2py.$i"
  echo "local_gap2.py [python3 $mode] m=5 matches the first run"
done
cp "$tmp/lg2py.1" logs/local_gap2_py.txt
# Both searches must agree on every row they share: the last infeasible width and the first feasible one.
for spec in "5 1 35 36" "5 0 33 34" "6 1 51 52"; do
  set -- $spec
  grep -qx "m=$1 mixed=$2 h=$3 infeasible" logs/local_gap.txt
  grep -q "^m=$1 mixed=$2 min_h=$4 " logs/local_gap.txt
  grep -qx "m=$1 mixed=$2 h=$3 infeasible" logs/local_gap2.txt
  grep -q "^m=$1 mixed=$2 h=$4 feasible " logs/local_gap2.txt
done
grep -qx 'm=5 mixed=1 h=35 infeasible' logs/local_gap2_py.txt
grep -q '^m=5 mixed=1 h=36 feasible ' logs/local_gap2_py.txt
echo 'm = 5, 6 window rows: two independent searches agree (m = 5 also in Python)'

if [ "$lean" = 1 ]; then
  ./lean/check.sh
fi
