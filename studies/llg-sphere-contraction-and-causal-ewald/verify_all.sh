#!/usr/bin/env bash
# Rebuild and re-check everything in this study. Exits nonzero on the first class of failure.
#   ./verify_all.sh            build, axiom audit, kernel replay, oracle in 3 modes, hygiene, checksums
#   ./verify_all.sh --clean    also discard this study's own build products first
#   ./verify_all.sh --refit    also regenerate expsum_fits.json and compare it byte for byte
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT
clean=0; refit=0
for a in "$@"; do
  case "$a" in
    --clean) clean=1 ;;
    --refit) refit=1 ;;
    *) echo "usage: $0 [--clean] [--refit]" >&2; exit 2 ;;
  esac
done

lean_part() {
  if [ "$clean" = 1 ]; then rm -rf .lake/build; fi
  lake build || return 1
  lake env lean VerifyAxioms.lean > "$tmp/axioms.txt" & a1=$!
  lake env leanchecker LlgEwald.Sphere LlgEwald.CayleyStep LlgEwald.LlgRounding & a2=$!
  lake env leanchecker LlgEwald.Dynamics LlgEwald.Rounding LlgEwald.ExpSum & a3=$!
  wait "$a1" && wait "$a2" && wait "$a3" || return 1
  diff -u axiom_audit.txt "$tmp/axioms.txt" || return 1
  grep -q '^axiom gate: .* 0 outside' "$tmp/axioms.txt" || return 1
  echo "OK lean: build, axiom audit, kernel replay"
}

python_part() {
  python3 -I -B verify_llg_ewald.py > "$tmp/m1.txt" & p1=$!
  python3 -I -O -B verify_llg_ewald.py > "$tmp/m2.txt" & p2=$!
  python3 -I -B -W error verify_llg_ewald.py > "$tmp/m3.txt" & p3=$!
  wait "$p1" && wait "$p2" && wait "$p3" || return 1
  for m in m1 m2 m3; do cmp oracle_output.txt "$tmp/$m.txt" || return 1; done
  echo "OK oracle: 3 isolated modes, stdout identical to oracle_output.txt"
  if [ "$refit" = 1 ]; then python3 -I -B fit_expsum.py --check 2>/dev/null || return 1; fi
}

lean_part > "$tmp/lean.log" 2>&1 & pl=$!
python_part > "$tmp/py.log" 2>&1 & pp=$!
rc=0
wait "$pp" || rc=1
cat "$tmp/py.log"
wait "$pl" || rc=1
tail -n 4 "$tmp/lean.log"
[ "$rc" = 0 ] || { echo "FAILED" >&2; exit 1; }

python3 -I -B - <<'PY'
import ast, pathlib, re, sys
bad = []
for p in sorted(pathlib.Path(".").glob("*.py")):
    for node in ast.walk(ast.parse(p.read_text(encoding="utf-8"))):
        if isinstance(node, ast.Assert):
            bad.append("%s:%d bare assert" % (p, node.lineno))
for node in ast.walk(ast.parse(pathlib.Path("verify_llg_ewald.py").read_text(encoding="utf-8"))):
    if isinstance(node, ast.Constant) and isinstance(node.value, float):
        bad.append("verify_llg_ewald.py:%d float literal" % node.lineno)
for p in sorted(pathlib.Path("LlgEwald").glob("*.lean")):
    for i, line in enumerate(p.read_text(encoding="utf-8").splitlines(), 1):
        if re.search(r"\b(sorry|admit|native_decide|unsafe|axiom)\b", line):
            bad.append("%s:%d %s" % (p, i, line.strip()))
bad += [str(p) for p in pathlib.Path(".").glob("__pycache__")]
print("\n".join(bad) if bad else "OK hygiene: 0 bare asserts, 0 float literals in the oracle, 0 sorry, 0 __pycache__")
sys.exit(bool(bad))
PY
sha256sum -c --quiet SHA256SUMS && echo "OK checksums"
