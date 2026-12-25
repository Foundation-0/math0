#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$SCRIPT_DIR"

BUILD_DIR="$(mktemp -d)"
trap 'rm -rf "$BUILD_DIR"' EXIT
export LEAN_PATH="$BUILD_DIR"
export PYTHONDONTWRITEBYTECODE=1

MODULES=(
  RigiditySemiring
  OrderedCurvatureRigidity
  UltrametricCurvatureRigidity
  MinimalObstructionQuartet
  CheckAxioms
)

echo "=== 1. Toolchain Check ==="
LEAN_VER="$(lean --version)"
echo "$LEAN_VER"
if [[ "$LEAN_VER" != *"4.36.0"* ]]; then
  echo "ERROR: Expected Lean 4.36.0, got: $LEAN_VER" >&2
  exit 1
fi

echo "=== 2. Forbidden Token & Pure-Init Hygiene Scan ==="
python3 -I -B - <<'PY'
import pathlib, re

files = [
    "RigiditySemiring.lean",
    "OrderedCurvatureRigidity.lean",
    "UltrametricCurvatureRigidity.lean",
    "MinimalObstructionQuartet.lean",
    "CheckAxioms.lean",
]
forbidden = [
    (r"\bsorry\b", "sorry"),
    (r"\badmit\b", "admit"),
    (r"\bnative_decide\b", "native_decide"),
    (r"\bpartial\b", "partial"),
    (r"\bunsafe\b", "unsafe"),
    (r"\bopaque\b", "opaque"),
    (r"^\s*axiom\b", "custom axiom"),
    (r"import\s+Mathlib", "Mathlib import"),
    (r"import\s+Std", "Std import"),
    (r"import\s+Batteries", "Batteries import"),
]
for fn in files:
    text = pathlib.Path(fn).read_text(encoding="utf-8")
    for pat, label in forbidden:
        m = re.search(pat, text, flags=re.MULTILINE)
        if m:
            raise RuntimeError(f"Forbidden token ({label}) in {fn}: {m.group(0)!r}")
print("HYGIENE_PASS files=5")
PY

echo "=== 3. Compile All Modules (-DwarningAsError=true) ==="
AXIOM_LOG="$BUILD_DIR/axioms.log"
for mod in "${MODULES[@]}"; do
  echo "  compiling ${mod}.lean"
  if [[ "$mod" == "CheckAxioms" ]]; then
    lean -DwarningAsError=true -o "$BUILD_DIR/${mod}.olean" "${mod}.lean" > "$AXIOM_LOG"
  else
    lean -DwarningAsError=true -o "$BUILD_DIR/${mod}.olean" "${mod}.lean"
  fi
done

echo "=== 4. Independent Kernel Replay (leanchecker -v on every module & --fresh on full closure) ==="
for mod in "${MODULES[@]}"; do
  leanchecker -v "$mod"
done
echo "  fresh kernel replay: CheckAxioms (full transitive closure)"
leanchecker --fresh CheckAxioms

echo "=== 5. Exhaustive Axiom & Theorem Coverage Audit ==="
python3 -I -B - "$AXIOM_LOG" <<'PY'
import pathlib, re, sys

allowed = {"propext", "Classical.choice", "Quot.sound"}
mods = [
    "RigiditySemiring",
    "OrderedCurvatureRigidity",
    "UltrametricCurvatureRigidity",
    "MinimalObstructionQuartet",
]
expected = set()
for m in mods:
    ns = []
    for line in pathlib.Path(f"{m}.lean").read_text(encoding="utf-8").splitlines():
        mm = re.match(r"^namespace\s+(\S+)", line)
        if mm:
            ns.append(mm.group(1))
        mm = re.match(r"^end\s+(\S+)", line)
        if mm and ns and ns[-1] == mm.group(1):
            ns.pop()
        mm = re.match(r"^theorem\s+(\S+)", line)
        if mm:
            expected.add(".".join(ns + [mm.group(1)]))

seen = set()
raw_lines = pathlib.Path(sys.argv[1]).read_text(encoding="utf-8").splitlines()
log_lines = []
for line in raw_lines:
    if line.startswith((" ", "\t")) and log_lines:
        log_lines[-1] = log_lines[-1] + " " + line.strip()
    elif line.strip():
        log_lines.append(line.strip())

for line in log_lines:
    m1 = re.match(r"^'(\S+)' does not depend on any axioms$", line)
    if m1:
        seen.add(m1.group(1))
        continue
    m2 = re.match(r"^'(\S+)' depends on axioms: \[(.*)\]$", line)
    if m2:
        name = m2.group(1)
        axs = {a.strip() for a in m2.group(2).split(",") if a.strip()}
        extra = axs - allowed
        if extra:
            raise RuntimeError(f"Disallowed axioms on {name}: {sorted(extra)}")
        seen.add(name)
        continue
    raise RuntimeError(f"Unexpected CheckAxioms output line: {line!r}")

missing = expected - seen
if missing:
    raise RuntimeError(f"Public theorems missing from CheckAxioms.lean: {sorted(missing)[:10]}")
print(f"AXIOMS_PASS public_theorems={len(seen)} allowed_only=True")
PY

echo "=== 6. Exact Python Verifier AST Audit & 3-Mode Isolation Parity ==="
python3 -I -B - <<'PY'
import ast, pathlib

src = pathlib.Path("verify.py").read_text(encoding="utf-8")
tree = ast.parse(src, filename="verify.py")
for node in ast.walk(tree):
    if isinstance(node, ast.Assert):
        raise RuntimeError(f"Disallowed bare assert at line {node.lineno}")
    if isinstance(node, ast.Constant) and isinstance(node.value, float):
        raise RuntimeError(f"Disallowed float literal at line {node.lineno}: {node.value!r}")
    if isinstance(node, ast.Name) and node.id == "float":
        raise RuntimeError(f"Disallowed float reference at line {node.lineno}")
print("PYTHON_AST_PASS asserts=0 floats=0")
PY

OUT1="$BUILD_DIR/py_mode1.out"
OUT2="$BUILD_DIR/py_mode2.out"
OUT3="$BUILD_DIR/py_mode3.out"
python3 -I -B verify.py > "$OUT1"
python3 -I -O -B verify.py > "$OUT2"
python3 -I -B -W error verify.py > "$OUT3"
cmp -s "$OUT1" "$OUT2"
cmp -s "$OUT1" "$OUT3"
cat "$OUT1"
echo "ALL_CHECKS_PASS"
