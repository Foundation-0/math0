#!/usr/bin/env bash
# Rebuild, audit and replay the Lean modules, then run the verifier in three modes.
set -euo pipefail
cd "$(dirname "$0")"
modules=(GramCovolume BsdQuotientIsogeny ExplicitFormulaSeparation)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

grep -Fx 'leanprover/lean4:v4.36.0' lean-toolchain
if grep -nE '\b(sorry|admit|native_decide)\b|^axiom |^import ' "${modules[@]/%/.lean}"; then
    echo "forbidden construct or import in a module" >&2
    exit 1
fi

lake build --wfail
lake env lean CheckAxioms.lean > "$work/axioms"
python3 -I -B - "$work/axioms" "${modules[@]}" <<'PY'
import re
import sys
from pathlib import Path

report = Path(sys.argv[1]).read_text()
modules = sys.argv[2:]
allowed = {"propext", "Classical.choice", "Quot.sound"}
names = []
for mod in modules:
    stack = []
    for line in Path(mod + ".lean").read_text().splitlines():
        m = re.match(r"namespace (\S+)", line)
        if m:
            stack.append(m[1])
        m = re.match(r"end (\S+)", line)
        if m and stack and stack[-1] == m[1]:
            stack.pop()
        m = re.match(r"\s*theorem (\S+)", line)
        if m:
            names.append(".".join(stack + [m[1]]))
audited = {}
for name, axioms in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", report):
    audited[name] = set(axioms.replace("\n", " ").replace(",", " ").split())
for name in re.findall(r"'([^']+)' does not depend on any axioms", report):
    audited[name] = set()
missing = [n for n in names if n not in audited]
bad = {n: a for n, a in audited.items() if a - allowed}
if missing or bad or len(audited) != len(names):
    raise SystemExit("axiom audit failed: missing=%s bad=%s" % (missing, bad))
print("Audited", len(names), "theorems across", len(modules), "modules")
PY

for mod in "${modules[@]}"; do
    lake env leanchecker -v "$mod" < /dev/null
    lake env leanchecker --fresh "$mod" < /dev/null
    echo "Both replays passed for $mod"
done

python3 -I -B verify_strong_bsd_cr.py > "$work/base"
python3 -I -O -B verify_strong_bsd_cr.py > "$work/optimized"
python3 -I -B -W error verify_strong_bsd_cr.py > "$work/strict"
cmp "$work/base" "$work/optimized"
cmp "$work/base" "$work/strict"
cmp "$work/base" verification/verify_output.txt
tail -n 1 "$work/base"
sha256sum "$work/base" | cut -d' ' -f1
