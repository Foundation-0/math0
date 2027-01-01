#!/usr/bin/env bash
set -euo pipefail

lake env lean --version
git -C .lake/packages/Arithmetic rev-parse HEAD

lake build Sub75ExactCertificateInit

echo "== Strict compile (-DwarningAsError=true) of all four theorem modules"
lake build Sub75ProjectiveAbc
for module in Sub75ExactCertificateInit DiscreteGumbelProjective Sub74ProjectiveAbc BelyiSyzygyAbcFusion; do
  lake env lean -DwarningAsError=true "lean/$module.lean"
done
echo "== Kernel replay (-v and --fresh): Sub75ExactCertificateInit"
lake env leanchecker -v Sub75ExactCertificateInit
lake env leanchecker --fresh Sub75ExactCertificateInit

lake build Sub75ProjectiveAbc
for module in DiscreteGumbelProjective Sub74ProjectiveAbc BelyiSyzygyAbcFusion; do
  echo "== Kernel replay (-v): $module"
  lake env leanchecker -v "$module"
done

audit="$(mktemp)"
trap 'rm -f "$audit"' EXIT
lake env lean lean/CheckAxioms.lean | tee "$audit"
python3 - "$audit" 139 <<'PY'
import re
import sys
from pathlib import Path

content = Path(sys.argv[1]).read_text(encoding="utf-8")
expected = int(sys.argv[2])
reports = re.findall(
    r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
    content,
)
if len(reports) != expected or len(dict(reports)) != len(reports):
    raise SystemExit(f"Unexpected axiom report count: {len(reports)} (expected {expected})")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, reported in reports:
    actual = {s.strip() for s in reported.split(",") if s.strip()}
    if not actual <= allowed:
        raise SystemExit(f"{name}: unexpected axioms {sorted(actual - allowed)}")
print(f"AXIOM AUDIT PASS: {len(reports)}/{expected} theorems within {sorted(allowed)}")
PY

echo "== Exact-Q Python oracle (3x modes) =="
out1="$(python3 -I -B scripts/verify_sub75_projective_abc.py)"
out2="$(python3 -I -O -B scripts/verify_sub75_projective_abc.py)"
out3="$(python3 -I -B -W error scripts/verify_sub75_projective_abc.py)"
if [ "$out1" != "$out2" ] || [ "$out1" != "$out3" ]; then
  echo "ERROR: Python oracle stdout diverged across interpreter modes!" >&2
  exit 1
fi
printf '%s\n' "$out1"
