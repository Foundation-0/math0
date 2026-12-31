#!/usr/bin/env bash
set -euo pipefail
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2 LEAN_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")/.."
python3 -I -B src/emit.py
test "$(grep '^import ' lean/Frontier.lean)" = 'import Init'
test "$(cat lean/lean-toolchain)" = 'leanprover/lean4:v4.37.1'
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cp lean/{Frontier.lean,lakefile.toml,lake-manifest.json,lean-toolchain} "$tmp/"
cd "$tmp"
lean --version | grep 'version 4.37.1,'
lake build --wfail 2>&1 | tee build.log
echo 'lake build --wfail RC=0'
python3 -I -B - <<'PY'
import collections
import re
from pathlib import Path
src = Path("Frontier.lean").read_text()
log = Path("build.log").read_text()
theorems = re.findall(r"^theorem (\w+)", src, re.M)
checks = re.findall(r"^#print axioms (\w+)", src, re.M)
actual = re.findall(r"'(Frontier\.[^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", log)
if collections.Counter(theorems) != collections.Counter(checks):
    raise ValueError("unchecked declarations")
if len(set(n for n, _ in actual)) != len(theorems) or len(actual) != len(theorems):
    raise ValueError("incomplete proof log")
for name, axioms in actual:
    if axioms and set(axioms.split(", ")) - {"propext", "Classical.choice", "Quot.sound"}:
        raise ValueError(name)
print(len(theorems), "theorems checked")
PY
lake env "$HOME/.local/bin/leanchecker" --fresh -v Frontier
echo 'fresh replay RC=0'
