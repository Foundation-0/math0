#!/usr/bin/env bash
set -euo pipefail

case "${1:-}" in
  sharp)
    target=AbcImprovedSharp
    modules=(AbcImproved.Defs AbcImproved.GluedSystem AbcImproved.OnLine
             AbcImproved.Pullback AbcImproved.Range AbcImproved.Vanishing
             AbcImproved.Count AbcImproved.Rational AbcImproved.Slope AbcImproved.Comparison
             AbcImproved.Tuned AbcImproved.StableLevel AbcImproved.PlainCount)
    # number of `#print axioms` reports in scripts/Audit-sharp.lean (not the number of modules above)
    expected=11
    ;;
  consequences)
    target=AbcImprovedConsequences
    modules=(Consequences.Wave4ABC Consequences.Wave4Block
             Consequences.ErdosPowerfulFromAbc Consequences.ErdosPowerfulBlocksFromAbc)
    expected=8
    ;;
  *) echo "Usage: bash scripts/check-package.sh {sharp|consequences}" >&2; exit 2 ;;
esac

lake env lean --version
git -C .lake/packages/Arithmetic rev-parse HEAD
lake build "$target"
for module in "${modules[@]}"; do
  echo "== Kernel replay: $module"
  lake env leanchecker -v "$module"
done

audit="$(mktemp)"
trap 'rm -f "$audit"' EXIT
lake env lean "scripts/Audit-$1.lean" | tee "$audit"
python3 - "$audit" "$expected" <<'PY'
import re
import sys
from pathlib import Path

content = Path(sys.argv[1]).read_text(encoding="utf-8")
reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", content)
if len(reports) != int(sys.argv[2]) or len(dict(reports)) != len(reports):
    raise SystemExit(f"Unexpected axiom report count: {reports!r}")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, reported in reports:
    actual = {s.strip() for s in reported.split(",") if s.strip()}
    if not actual <= allowed:
        raise SystemExit(f"{name}: unexpected axioms {sorted(actual - allowed)}")
PY
