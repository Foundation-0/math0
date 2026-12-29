#!/usr/bin/env bash
set -euo pipefail
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
scratch=$(mktemp -d "$PWD/../.replay.XXXXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
export TMPDIR="$scratch"
flags=(-std=c++17 -O3 -march=native -Wall -Wextra -Werror)
g++ "${flags[@]}" search.cpp -o "$scratch/search"
g++ "${flags[@]}" check.cpp -o "$scratch/check"
"$scratch/search" > "$scratch/replay"
cmp colouring.txt "$scratch/replay"
"$scratch/check" < colouring.txt
python3 -I -B -W error test_checks.py "$scratch"
python3 -I -B -W error structure.py

mkdir "$scratch/proof"
cp SquareClique.lean lakefile.toml lake-manifest.json lean-toolchain "$scratch/proof/"
(
    cd "$scratch/proof"
    test "$(cat lean-toolchain)" = "leanprover/lean4:v4.37.1"
    test "$(grep -E '^[[:space:]]*import[[:space:]]' SquareClique.lean)" = "import Init"
    lean --version | grep -F 'version 4.37.1,'
    (lake build --wfail && lake env "$HOME/.local/bin/leanchecker" --fresh SquareClique) 2>&1 | tee "$scratch/proof.log"
    python3 -I -B -W error - "$scratch/proof.log" <<'PY'
import re
import sys
from pathlib import Path

log = Path(sys.argv[1]).read_text(encoding="utf-8")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name in ("checked", "counterexample", "avoids", "restriction",
             "ramsey_lower_bound", "family_lower_bound"):
    prefix = "'SquareClique." + name + "' "
    reports = re.findall(re.escape(prefix) + r"depends on axioms: \[([^\]]*)\]", log)
    if not reports and prefix + "does not depend on any axioms" not in log:
        raise SystemExit("missing axiom report for " + name)
    for report in reports:
        if set(report.split(", ")) - allowed - {""}:
            raise SystemExit("unexpected axiom in " + name)
print("Fresh kernel check passed with standard axioms only.")
PY
)
