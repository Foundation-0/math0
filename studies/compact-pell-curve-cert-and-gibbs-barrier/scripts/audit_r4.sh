#!/usr/bin/env bash
# 3-mode R4 parity (-I -B, -I -O -B, -I -B -W error) + AST audit
# (0 float literals, 0 float() calls, 0 math references, 0 bare assert).
set -euo pipefail
cd "$(dirname "$0")"
ast_audit() {
  python3 -I -B - "$1" <<'PY'
import ast, sys
src = open(sys.argv[1]).read()
t = ast.parse(src)
fl = sum(1 for n in ast.walk(t) if isinstance(n, ast.Constant) and isinstance(n.value, float))
fc = sum(1 for n in ast.walk(t) if isinstance(n, ast.Call) and getattr(n.func, "id", "") == "float")
fm = sum(1 for n in ast.walk(t) if isinstance(n, ast.Name) and n.id == "math")
asr = sum(1 for n in ast.walk(t) if isinstance(n, ast.Assert))
print(f"{sys.argv[1]}: float_literals={fl} float_calls={fc} math_refs={fm} bare_asserts={asr}")
sys.exit(1 if fl + fc + fm + asr else 0)
PY
}
for f in trackA_emit_pell_instances.py trackA_emit_curve_instances.py; do
  ast_audit "$f"
done
for f in trackA_compact_pell_cert.py trackA_curve_cert.py trackB_gibbs_barrier.py trackC_witness_check.py; do
  ast_audit "$f"
  h1=$(python3 -I -B "$f" | sha256sum | cut -c1-16)
  h2=$(python3 -I -O -B "$f" | sha256sum | cut -c1-16)
  h3=$(python3 -I -B -W error "$f" | sha256sum | cut -c1-16)
  if [ "$h1" = "$h2" ] && [ "$h2" = "$h3" ]; then echo "  R4 parity OK $h1"; else echo "  R4 MISMATCH $h1 $h2 $h3"; exit 1; fi
done
