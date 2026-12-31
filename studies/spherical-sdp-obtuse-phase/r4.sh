#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C

ROOT="$(cd "$(dirname "$0")" && pwd)"
cd "$ROOT"

TMPDIR_RUN="$(mktemp -d)"
CLEAN_LAKE=0
cleanup() {
  rm -rf "$TMPDIR_RUN"
  if [ "$CLEAN_LAKE" -eq 1 ]; then
    rm -rf "$ROOT/lean/.lake"
  fi
}
trap cleanup EXIT

EXPECTED_MANIFEST_COUNT=30
EXPECTED_BUNDLE_TREE_SHA="b2c378e22d6dd4e78b6b3a100928c0d9d842a622e39ef2fa0d534ec6d65aba2b"

echo "=== [1/5] Pre-Python Symlink Ban, Clean-Lake Check, Strict SHA256SUMS (30/30) & Static Hygiene ==="
test -f SHA256SUMS
if [ -L "$ROOT/lean/.lake" ] || [ -e "$ROOT/lean/.lake" ]; then
  echo "FAIL: pre-existing or symlinked lean/.lake forbidden (cold build required)" >&2
  exit 1
fi
CLEAN_LAKE=1

# Explicit pre-Python symlink ban (catches both unlisted and manifest-listed symlinks)
SYMLINKS="$(find . -path './lean/.lake' -prune -o -type l -print)"
if [ -n "$SYMLINKS" ]; then
  echo "FAIL: symlink detected: $SYMLINKS" >&2
  exit 1
fi

# Reject malformed lines, comments, tabs, spaces, or '..' in SHA256SUMS before shasum
if grep -nvE '^[0-9a-f]{64}  [A-Za-z0-9_./-]+$' SHA256SUMS; then
  echo "FAIL: malformed line in SHA256SUMS" >&2
  exit 1
fi
if grep -nE '(^| )\.\./|/\.\./|/\.\.$' SHA256SUMS; then
  echo "FAIL: parent-dir traversal in SHA256SUMS" >&2
  exit 1
fi

TRACKED_COUNT="$(wc -l < SHA256SUMS | tr -d ' ')"
if [ "$TRACKED_COUNT" != "$EXPECTED_MANIFEST_COUNT" ]; then
  echo "FAIL: expected $EXPECTED_MANIFEST_COUNT manifest entries, got $TRACKED_COUNT" >&2
  exit 1
fi

# Strict SHA-256 verification (prints failing filename on mismatch)
if ! shasum -a 256 --strict -c SHA256SUMS > "$TMPDIR_RUN/sha_check.out" 2>&1; then
  cat "$TMPDIR_RUN/sha_check.out" >&2
  exit 1
fi
TREE_SHA="$(grep -v '  r4\.sh$' SHA256SUMS | LC_ALL=C sort -k2 | shasum -a 256 | awk '{print $1}')"
if [ "$TREE_SHA" != "$EXPECTED_BUNDLE_TREE_SHA" ]; then
  echo "FAIL: bundle tree digest drift: $TREE_SHA != $EXPECTED_BUNDLE_TREE_SHA" >&2
  exit 1
fi

# Bidirectional completeness over ALL non-directory entries (no .DS_Store or .git exclusion)
(
  cd "$ROOT"
  find . ! -type d \
    ! -path './SHA256SUMS' \
    ! -path './lean/.lake/*' \
    | sed 's|^\./||' | sort
) > "$TMPDIR_RUN/actual_files.txt"
awk '{print $2}' SHA256SUMS | sort > "$TMPDIR_RUN/manifest_files.txt"
diff -u "$TMPDIR_RUN/manifest_files.txt" "$TMPDIR_RUN/actual_files.txt"
echo "MANIFEST_BIDIRECTIONAL_OK count=$TRACKED_COUNT"

# Zero __pycache__ or .pyc
if find "$ROOT" -path "$ROOT/lean/.lake" -prune -o \( -name '__pycache__' -o -name '*.pyc' \) -print | grep -q .; then
  echo "FAIL: __pycache__ or .pyc found" >&2
  exit 1
fi

# Zero CRLF, zero U+2028/U+2029, zero host paths across all manifested files
HOST_RE="$(printf '\x2fUsers\x2f|\x2fhome\x2f')"
while IFS= read -r rel; do
  if grep -q $'\r' "$rel"; then
    echo "FAIL: CRLF in $rel" >&2
    exit 1
  fi
  if grep -q $'\xe2\x80\xa8' "$rel" || grep -q $'\xe2\x80\xa9' "$rel"; then
    echo "FAIL: U+2028/U+2029 in $rel" >&2
    exit 1
  fi
  if grep -qE "$HOST_RE" "$rel"; then
    echo "FAIL: host path leak in $rel" >&2
    exit 1
  fi
done < "$TMPDIR_RUN/manifest_files.txt"

# Pin exact Lean toolchain & warningAsError configuration
if [ "$(tr -d '\n' < lean/lean-toolchain)" != "leanprover/lean4:v4.36.0" ]; then
  echo "FAIL: unexpected lean-toolchain: $(cat lean/lean-toolchain)" >&2
  exit 1
fi
if ! grep -q 'moreLeanArgs = \["-DwarningAsError=true"\]' lean/lakefile.toml; then
  echo "FAIL: warningAsError missing from lean/lakefile.toml" >&2
  exit 1
fi

# Recursive Lean source scan (catches subdirectories, metaprogramming, macro_rules, sorryAx, partial)
find lean -path 'lean/.lake' -prune -o -name '*.lean' -print | sort > "$TMPDIR_RUN/all_lean.txt"
while IFS= read -r lf; do
  if grep -nE '\b(sorry|sorryAx|admit|axiom|native_decide|unsafe|implemented_by|extern|Float|partial|set_option|macro_rules|elab_rules|elab|syntax|addDecl|mkIdent|mkSimple)\b|@\[[^]]*macro' "$lf"; then
    echo "FAIL: banned Lean token in $lf" >&2
    exit 1
  fi
  if [ "$lf" != "lean/CheckSignatures.lean" ]; then
    if grep -nE '^\s*import\s+Lean\b|^\s*#eval\b' "$lf"; then
      echo "FAIL: import Lean or #eval forbidden in proof file $lf" >&2
      exit 1
    fi
  fi
done < "$TMPDIR_RUN/all_lean.txt"
echo "STATIC_HYGIENE_OK=1"

echo "=== [2/5] Exact-Q Oracle & 24/24 Kind-Pinned Fault Suite (3-Mode -I Parity) ==="
EXPECTED_VERDICT_SHA="b7511bf2ed9a9d90d797ce946f47f8ed3c9915e0ec7f88f7805254f8c325c973"
PRE_VERDICT_SHA="$(shasum -a 256 data/f0a_counterfactual_verdict.json | awk '{print $1}')"
if [ "$PRE_VERDICT_SHA" != "$EXPECTED_VERDICT_SHA" ]; then
  echo "FAIL: pre-run verdict sha $PRE_VERDICT_SHA != pinned $EXPECTED_VERDICT_SHA" >&2
  exit 1
fi
run_oracle_mode() {
  local tag="$1"
  shift
  if ! python3 "$@" verify_f0a_oracle.py --fault-test > "$TMPDIR_RUN/${tag}.out" 2> "$TMPDIR_RUN/${tag}.err"; then
    echo "FAIL: oracle mode $tag failed:" >&2
    cat "$TMPDIR_RUN/${tag}.err" >&2
    exit 1
  fi
  if [ -s "$TMPDIR_RUN/${tag}.err" ]; then
    echo "FAIL: non-empty stderr in $tag:" >&2
    cat "$TMPDIR_RUN/${tag}.err" >&2
    exit 1
  fi
}

run_oracle_mode m1 -I -B
run_oracle_mode m2 -I -O -B
run_oracle_mode m3 -I -B -W error

POST_VERDICT_SHA="$(shasum -a 256 data/f0a_counterfactual_verdict.json | awk '{print $1}')"
if [ "$PRE_VERDICT_SHA" != "$POST_VERDICT_SHA" ]; then
  echo "FAIL: shipped verdict modified during oracle run" >&2
  exit 1
fi

diff -u "$TMPDIR_RUN/m1.out" "$TMPDIR_RUN/m2.out"
diff -u "$TMPDIR_RUN/m1.out" "$TMPDIR_RUN/m3.out"
ORACLE_SHA="$(shasum -a 256 "$TMPDIR_RUN/m1.out" | awk '{print $1}')"
echo "ORACLE_3MODE_PARITY_SHA256=$ORACLE_SHA"

sed '$d' "$TMPDIR_RUN/m1.out" > "$TMPDIR_RUN/live_receipts.json"
diff -u data/f0a_exact_receipts.json "$TMPDIR_RUN/live_receipts.json"
python3 -I -B -c '
import json, sys
def no_dupes(pairs):
    d = {}
    for k, v in pairs:
        if k in d:
            raise SystemExit(f"duplicate JSON key: {k}")
        d[k] = v
    return d
doc = json.loads(open(sys.argv[1], encoding="utf-8").read(), object_pairs_hook=no_dupes)
fs = doc["fault_suite"]
cg = doc["counterfactual_verdict_graded"]
sv = doc["shipped_verdict_check"]
if doc["vendored_harness_files_pinned"] != 11:
    raise SystemExit("bad vendor pin count")
if (fs["fault_tests_passed"], fs["fault_tests_total"], fs["distinct_error_kinds"], fs["clean_twins_passed"]) != (24, 24, 24, 24):
    raise SystemExit(f"bad fault counts: {fs}")
if type(cg["all_gates_passed"]) is not bool or cg["all_gates_passed"] is not True:
    raise SystemExit(f"bad all_gates_passed: {cg}")
if cg["final_score"] != "1.000000000000" or type(cg["harness_selftest_passed"]) is not bool or cg["harness_selftest_passed"] is not True:
    raise SystemExit(f"bad counterfactual grade: {cg}")
if sv["shipped_verdict_byte_exact"] is not True or sv["shipped_grade_exact_match"] is not True:
    raise SystemExit(f"bad shipped verdict check: {sv}")
print("ORACLE_PINNED_COUNTS_OK=1")
' "$TMPDIR_RUN/live_receipts.json"

echo "=== [3/5] Direct Vendored Foundation-0/counterfactual-harness CLI Replay (-I -B) ==="
python3 -I -B -c 'import sys, runpy; sys.path.insert(0, "vendor"); sys.argv = ["counterfactual_harness", "self-test"]; runpy.run_module("counterfactual_harness", run_name="__main__")' > "$TMPDIR_RUN/cf_selftest.json" 2> /dev/null
python3 -I -B -c 'import sys, runpy; sys.path.insert(0, "vendor"); sys.argv = ["counterfactual_harness", "grade", "data/f0a_counterfactual_verdict.json"]; runpy.run_module("counterfactual_harness", run_name="__main__")' > "$TMPDIR_RUN/cf_grade.json"
python3 -I -B -c '
import json, sys
def no_dupes(pairs):
    d = {}
    for k, v in pairs:
        if k in d:
            raise SystemExit(f"duplicate JSON key: {k}")
        d[k] = v
    return d
st = json.loads(open(sys.argv[1], encoding="utf-8").read(), object_pairs_hook=no_dupes)
live = json.loads(open(sys.argv[2], encoding="utf-8").read(), object_pairs_hook=no_dupes)
saved = json.loads(open(sys.argv[3], encoding="utf-8").read(), object_pairs_hook=no_dupes)
receipts = json.loads(open(sys.argv[4], encoding="utf-8").read(), object_pairs_hook=no_dupes)
json.loads(open(sys.argv[5], encoding="utf-8").read(), object_pairs_hook=no_dupes)
if type(st.get("all_passed")) is not bool or st.get("all_passed") is not True:
    raise SystemExit("counterfactual_harness self-test failed")
if type(saved.get("all_gates_passed")) is not bool or saved.get("all_gates_passed") is not True:
    raise SystemExit("saved all_gates_passed must be bool True")
expected_vsha = receipts["counterfactual_verdict_graded"]["verdict_sha256"]
live_sha = live.get("verdict_sha256")
if live_sha != expected_vsha:
    raise SystemExit(f"CLI verdict_sha256 {live_sha} != live oracle {expected_vsha}")
def exact_typed_eq(a, b):
    if type(a) is not type(b):
        return False
    if isinstance(a, dict):
        return a.keys() == b.keys() and all(exact_typed_eq(a[k], b[k]) for k in a)
    if isinstance(a, list):
        return len(a) == len(b) and all(exact_typed_eq(x, y) for x, y in zip(a, b))
    return a == b
for k, v in live.items():
    if not exact_typed_eq(saved.get(k), v):
        raise SystemExit(f"CLI grade mismatch on {k}: {v} != {saved.get(k)}")
extra_keys = set(saved.keys()) - set(live.keys())
if extra_keys != {"harness_source", "harness_selftest_passed"}:
    raise SystemExit(f"unexpected extra keys in saved grade: {extra_keys}")
if type(saved["harness_selftest_passed"]) is not bool or saved["harness_selftest_passed"] is not True:
    raise SystemExit("saved harness_selftest_passed is not bool True")
src = saved["harness_source"]
if src != "Foundation-0/counterfactual-harness (vendored, digest-pinned)":
    raise SystemExit(f"unexpected harness_source: {src}")
print("CF_CLI_GRADE_OK score=" + live["final_score"] + " verdict_sha256=" + live["verdict_sha256"])
' "$TMPDIR_RUN/cf_selftest.json" "$TMPDIR_RUN/cf_grade.json" data/f0a_counterfactual_grade.json "$TMPDIR_RUN/live_receipts.json" data/f0a_counterfactual_verdict.json

echo "=== [4/5] Pure-Init Lean v4.36.0 Build, Structural Signatures (1,153 Consts), Axiom Diff & leanchecker ==="
(
  cd "$ROOT/lean"
  LEAN_NUM_THREADS=1 lake build
  LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true CheckSignatures.lean > "$TMPDIR_RUN/check_sig.txt"
  grep -qx "F0A_CHECK_SIGNATURES_ALL_1153_OK=1" "$TMPDIR_RUN/check_sig.txt"
  echo "LEAN_STRUCTURAL_SIGNATURES_OK=1"
  LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true VerifyAxioms.lean > "$TMPDIR_RUN/axioms.txt"
  diff -u axioms_receipt.txt "$TMPDIR_RUN/axioms.txt"
  AXIOM_COUNT="$(grep -c "depends on axioms:" "$TMPDIR_RUN/axioms.txt")"
  DISTINCT_COUNT="$(grep "depends on axioms:" "$TMPDIR_RUN/axioms.txt" | awk -F"'" "{print \$2}" | sort -u | wc -l | tr -d " ")"
  if [ "$AXIOM_COUNT" != "196" ] || [ "$DISTINCT_COUNT" != "196" ]; then
    echo "FAIL: expected 196 distinct audited declarations, got count=$AXIOM_COUNT distinct=$DISTINCT_COUNT" >&2
    exit 1
  fi
  if grep -iE "sorryAx|ofReduceBool|trustCompiler|Lean\.of" "$TMPDIR_RUN/axioms.txt"; then
    echo "FAIL: forbidden axiom detected" >&2
    exit 1
  fi
  BAD_AXIOMS="$(grep "depends on axioms:" "$TMPDIR_RUN/axioms.txt" | grep -v '\[propext, Classical.choice, Quot.sound\]' || true)"
  if [ -n "$BAD_AXIOMS" ]; then
    echo "FAIL: unexpected axiom set: $BAD_AXIOMS" >&2
    exit 1
  fi
  echo "LEAN_AXIOM_AUDIT_OK count=$AXIOM_COUNT distinct=$DISTINCT_COUNT axioms=[propext, Classical.choice, Quot.sound]"
  LEAN_NUM_THREADS=1 lake env leanchecker --fresh SphericalSDPPhase
  LEAN_NUM_THREADS=1 lake env leanchecker --fresh VerifyAxioms
  echo "LEANCHECKER_FRESH_OK=1"
)

echo "=== [5/5] Final Hygiene & Post-Run Manifest Re-Check ==="
if find "$ROOT" -path "$ROOT/lean/.lake" -prune -o \( -name '__pycache__' -o -name '*.pyc' \) -print | grep -q .; then
  echo "FAIL: bytecode created during run" >&2
  exit 1
fi
shasum -a 256 --strict -c SHA256SUMS > /dev/null
echo "F0A_R4_ALL_GREEN=1"
