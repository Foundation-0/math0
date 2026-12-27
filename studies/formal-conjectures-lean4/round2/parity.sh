#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES=""
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for name in oracle laver; do
  file=verify_round2.py
  if [[ $name == laver ]]; then file=verify_round2_laver.py; fi
  python3 -I -B -c 'import ast, pathlib, sys
if any(isinstance(n, ast.Assert) for n in ast.walk(ast.parse(pathlib.Path(sys.argv[1]).read_text()))):
    sys.exit("assert found")' "$file"
  for mode in IB IOB IBWerror; do
    case $mode in
      IB) args=(-I -B);;
      IOB) args=(-I -O -B);;
      IBWerror) args=(-I -B -W error);;
    esac
    log=r2_${name}_$mode
    python3 "${args[@]}" "$file" >"$tmp/$log.out" 2>"$tmp/$log.err"
    test ! -s "$tmp/$log.err"
    cmp "$tmp/$log.out" "$tmp/r2_${name}_IB.out"
    cmp "$tmp/$log.out" "$log.out"
    cmp "$tmp/$log.err" "$log.err"
  done
  grep -x "ROUND2_${name^^}_OK" "$tmp/r2_${name}_IB.out"
done
test -z "$(find . -name __pycache__ -print -quit)"
