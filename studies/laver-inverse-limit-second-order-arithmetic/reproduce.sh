#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c --quiet SHA256SUMS
export PYTHONDONTWRITEBYTECODE=1
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 $flags py/verify_laver.py | cmp - results/laver_checks.json
done
cd lean
lake build --wfail
lake env lean Audit.lean | cmp - ../results/axioms.txt
lake env leanchecker --fresh -v LaverInverseLimit </dev/null
echo "all checks passed"
