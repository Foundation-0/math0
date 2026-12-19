#!/usr/bin/env python3
"""Check a captured Lean `#print axioms` log against the sources in this directory.

Usage: python3 -I -B check_axioms.py AXIOMS_LOG
       python3 -I -B check_axioms.py --static

`--static` only checks the sources: every public theorem must be followed by (i.e. the
file must contain) a `#print axioms` line naming it. It does not run Lean.

AXIOMS_LOG is the concatenated stdout of compiling the nine modules with `lean`.
The script fails unless (a) every public (non-private) `theorem` declared in the
nine modules has a `#print axioms` report in the log (matched by the declaration's
last name component), and (b) every report lists only `propext`,
`Classical.choice` and `Quot.sound` (or no axioms at all).

It does not run Lean and cannot validate a log that was not produced by Lean.
"""
import re
import sys
from pathlib import Path

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
MODULES = [
    "AffineRefinement", "AffineExpansion", "ShiftedProducts", "IteratedShiftedProducts",
    "PolynomialExpansion", "GenericHyperplaneJacobian", "GenericManyTermAbc",
    "GenericFermatCatalan", "FrontierNegativeControls",
]


def static() -> int:
    here = Path(__file__).resolve().parent
    missing = []
    total = 0
    for mod in MODULES:
        text = (here / f"{mod}.lean").read_text(encoding="utf-8")
        printed = {p.rsplit(".", 1)[-1] for p in re.findall(r"^#print axioms (\S+)", text, re.M)}
        for m in re.finditer(r"^(?:protected\s+)?theorem\s+([^\s:({\[]+)", text, re.M):
            total += 1
            if m.group(1) not in printed:
                missing.append((mod, m.group(1)))
    print(f"public theorems: {total}; without #print axioms line: {len(missing)}")
    if missing:
        print(missing)
        return 1
    return 0


def main(log_path: str) -> int:
    here = Path(__file__).resolve().parent
    log = Path(log_path).read_text(encoding="utf-8")
    reports = {}
    for name, body in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log):
        reports[name] = {s.strip() for s in body.split(",") if s.strip()}
    for name in re.findall(r"'([^']+)' does not depend on any axioms", log):
        reports[name] = set()

    bad = {n: sorted(a - ALLOWED) for n, a in reports.items() if not a <= ALLOWED}
    if bad:
        print("unexpected axioms:", bad)
        return 1

    declared = []
    for mod in MODULES:
        text = (here / f"{mod}.lean").read_text(encoding="utf-8")
        for m in re.finditer(r"^(?:protected\s+)?theorem\s+([^\s:({\[]+)", text, re.M):
            declared.append((mod, m.group(1)))
    last = {n.rsplit(".", 1)[-1] for n in reports}
    missing = [(mod, n) for mod, n in declared if n.rsplit(".", 1)[-1] not in last]
    print(f"public theorems declared: {len(declared)}; axiom reports: {len(reports)}")
    if missing:
        print("theorems without a #print axioms report:", missing)
        return 1
    print("all reports use only propext / Classical.choice / Quot.sound")
    return 0


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    sys.exit(static() if sys.argv[1] == "--static" else main(sys.argv[1]))
