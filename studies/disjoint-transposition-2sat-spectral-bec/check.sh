#!/usr/bin/env bash
set -euo pipefail

export CUDA_VISIBLE_DEVICES=""
export PYTHONDONTWRITEBYTECODE=1

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT

echo "[1/5] Python AST hygiene (zero bare asserts, zero float literals, zero CRLF)"
python3 -I -B - "$DIR/python/verify_dt_2sat_bec.py" <<'PY'
import ast, pathlib, sys
p = pathlib.Path(sys.argv[1])
raw = p.read_bytes()
if b"\r" in raw:
    raise SystemExit(f"CRLF forbidden in {p}")
tree = ast.parse(raw.decode("utf-8"), filename=str(p))
for node in ast.walk(tree):
    if isinstance(node, ast.Assert):
        raise SystemExit(f"Bare assert in {p}:{getattr(node, 'lineno', 0)}")
    if isinstance(node, ast.Constant) and isinstance(node.value, float):
        raise SystemExit(f"Float literal in {p}:{getattr(node, 'lineno', 0)}")
print("AST_HYGIENE_PASS=1")
PY

echo "[2/5] Python isolated 3x runs (-I -B, -I -O -B, -I -B -W error) & deterministic parity"
python3 -I -B "$DIR/python/verify_dt_2sat_bec.py" --quiet --out "$TMP/cert_ib.json"
python3 -I -O -B "$DIR/python/verify_dt_2sat_bec.py" --quiet --out "$TMP/cert_iob.json"
python3 -I -B -W error "$DIR/python/verify_dt_2sat_bec.py" --quiet --out "$TMP/cert_iw.json"
cmp -s "$DIR/certificate.json" "$TMP/cert_ib.json"
cmp -s "$DIR/certificate.json" "$TMP/cert_iob.json"
cmp -s "$DIR/certificate.json" "$TMP/cert_iw.json"
python3 -I -B - "$TMP/cert_ib.json" <<'PY'
import json, sys
c = json.loads(open(sys.argv[1], encoding="utf-8").read())
s = c["summary"]
if not s["all_pass"]:
    raise SystemExit("summary.all_pass is false")
if s["twosat_counterexamples"] != 0:
    raise SystemExit("twosat_counterexamples != 0")
if s["mutants_killed"] < 64 or s["mutants_killed"] != s["mutants_total"]:
    raise SystemExit(f"mutant kill failure: {s['mutants_killed']}/{s['mutants_total']}")
if not c["trap"]["misclassified"]:
    raise SystemExit("binary64 trap did not trigger")
print(f"PYTHON_3X_PASS=1 mutants={s['mutants_killed']}/{s['mutants_total']}")
PY

echo "[3/5] C11 -O3 build, parity & throughput benchmark"
cc -std=c11 -O3 -Wall -Wextra -Werror -pedantic \
    "$DIR/src/dt_2sat_bec_cert.c" -o "$TMP/dt_2sat_bec_cert"
"$TMP/dt_2sat_bec_cert" "$DIR/dt_bec_input.txt" "$TMP/cert_c_o3.json"
cmp -s "$DIR/certificate.json" "$TMP/cert_c_o3.json"
"$TMP/dt_2sat_bec_cert" --bench "$DIR/dt_bec_input.txt"

echo "[4/5] C11 ASan+UBSan build & parity"
cc -std=c11 -O1 -g -fsanitize=address,undefined -Wall -Wextra -Werror -pedantic \
    "$DIR/src/dt_2sat_bec_cert.c" -o "$TMP/dt_2sat_bec_cert_asan"
"$TMP/dt_2sat_bec_cert_asan" "$DIR/dt_bec_input.txt" "$TMP/cert_c_asan.json"
cmp -s "$DIR/certificate.json" "$TMP/cert_c_asan.json"
echo "C11_PARITY_PASS=1"

echo "[5/5] Lean 4.36.0 pure-Init build, 0-axiom audit & leanchecker --fresh"
LAKE_BIN="$(command -v lake || true)"
if [ -z "$LAKE_BIN" ] && [ -x "$HOME/.elan/bin/lake" ]; then
    LAKE_BIN="$HOME/.elan/bin/lake"
fi
if [ -z "$LAKE_BIN" ]; then
    echo "error: lake not found on PATH or \$HOME/.elan/bin/lake" >&2
    exit 1
fi
"$LAKE_BIN" --dir "$DIR/lean" build

python3 -I -B - "$DIR/lean" "$LAKE_BIN" "$TMP/CheckAxioms.lean" <<'PY'
import pathlib, re, subprocess, sys
lean_dir, lake_bin, out_lean = pathlib.Path(sys.argv[1]), sys.argv[2], pathlib.Path(sys.argv[3])
src = (lean_dir / "DisjointTranspositionBecCert.lean").read_text(encoding="utf-8")
thms = re.findall(r"^theorem\s+([A-Za-z0-9_']+)", src, re.M)
if not thms:
    raise SystemExit("no public theorems found")
lines = ["import DisjointTranspositionBecCert"] + [f"#print axioms DTBEC.{t}" for t in thms]
out_lean.write_text("\n".join(lines) + "\n", encoding="utf-8")
p = subprocess.run([lake_bin, "--dir", str(lean_dir), "env", "lean", str(out_lean)],
                   capture_output=True, text=True)
if p.returncode != 0:
    raise SystemExit(f"axiom check failed (rc={p.returncode}): {p.stderr}")
out_lines = [ln for ln in p.stdout.splitlines() if ln.strip()]
bad = [ln for ln in out_lines if "does not depend on any axioms" not in ln]
if len(out_lines) != len(thms) or bad:
    raise SystemExit(f"unexpected axioms: {bad[:5]} (printed {len(out_lines)}/{len(thms)})")
print(f"LEAN_AXIOMS_PASS=1 theorems={len(thms)}/{len(thms)} axioms=[]")
PY

LEANCHECKER_BIN="$(command -v leanchecker || true)"
if [ -z "$LEANCHECKER_BIN" ] && [ -x "$HOME/.local/bin/leanchecker" ]; then
    LEANCHECKER_BIN="$HOME/.local/bin/leanchecker"
fi
if [ -n "$LEANCHECKER_BIN" ]; then
    LP="$("$LAKE_BIN" --dir "$DIR/lean" env printenv LEAN_PATH)"
    LEAN_PATH="$LP" python3 -I -B - "$LEANCHECKER_BIN" <<'PY'
import resource, subprocess, sys, time
t0 = time.monotonic()
r = subprocess.run([sys.argv[1], "--fresh", "DisjointTranspositionBecCert"])
dt = time.monotonic() - t0
rss_mib = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss / 1024.0
if r.returncode != 0:
    raise SystemExit(f"leanchecker --fresh failed (rc={r.returncode})")
print(f"LEANCHECKER_FRESH_PASS=1 elapsed_s={dt:.3f} maxrss_mib={rss_mib:.2f}")
PY
else
    echo "note: leanchecker not installed; skipped --fresh kernel replay"
fi

echo "ALL_CHECKS_PASS=1"
