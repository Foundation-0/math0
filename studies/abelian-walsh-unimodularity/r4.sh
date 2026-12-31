#!/bin/sh
set -eu
unset CDPATH

# ---------------------------------------------------------------------------
# Path guard, before anything else runs. The script, its directory and every
# parent must be real. The logical path (which keeps symlinks) has to equal the
# physical one. The only links allowed are the two that macOS itself ships,
# /tmp and /var, which point into /private.
# ---------------------------------------------------------------------------
SCRIPT_DIR="$(dirname -- "$0")"
if [ -L "$0" ] || [ -L "$SCRIPT_DIR" ]; then
    echo "FAIL: symlinked script or bundle directory forbidden" >&2
    exit 1
fi
LOGICAL_ROOT="$(cd -L -- "$SCRIPT_DIR" && pwd -L)"
PHYSICAL_ROOT="$(cd -P -- "$SCRIPT_DIR" && pwd -P)"
NORM_ROOT="$LOGICAL_ROOT"
for SYS_LINK in /tmp /var; do
    if [ -L "$SYS_LINK" ] && [ "$(cd -P -- "$SYS_LINK" && pwd -P)" = "/private$SYS_LINK" ]; then
        case "$LOGICAL_ROOT" in
            "$SYS_LINK"/*) NORM_ROOT="/private$LOGICAL_ROOT" ;;
        esac
    fi
done
if [ -L "$LOGICAL_ROOT" ] || [ "$NORM_ROOT" != "$PHYSICAL_ROOT" ]; then
    echo "FAIL: symlinked bundle root or parent directory forbidden ($LOGICAL_ROOT -> $PHYSICAL_ROOT)" >&2
    exit 1
fi
cd -P -- "$PHYSICAL_ROOT"

VERDICT_SHA_PIN="9da11973b5d06142d7d5b7feb8335fd5f961f9231b509631d8b1e02f49d4d32c"

# The exact set of directories. An empty or extra directory fails, since a file
# manifest alone cannot see it.
dir_inventory() {
    find . -type d -print | LC_ALL=C sort
}
# Everything that is neither a regular file nor a directory: symlinks, FIFOs,
# sockets and devices. Reading a FIFO would block, so this runs before any read.
special_nodes() {
    find . ! -type d ! -type f -print
}
DIRS_WANT=".
./data
./lean
./lean/AbelianWalsh
./src
./vendor
./vendor/counterfactual_harness"

# ---------------------------------------------------------------------------
# Stage 1 runs before Lean or Python. The trap that deletes lean/.lake is only
# installed once this stage has passed, so a pre-seeded lean/.lake is reported
# and never deleted.
# ---------------------------------------------------------------------------
echo "[1/6] Checking pre-seeded build ban, regular-file rule, directory inventory, and bidirectional SHA256SUMS manifest..."
if [ -e lean/.lake ] || [ -L lean/.lake ]; then
    echo "FAIL: pre-seeded lean/.lake forbidden" >&2
    exit 1
fi
SPECIAL="$(special_nodes)"
if [ -n "$SPECIAL" ]; then
    printf '%s\n' "$SPECIAL" >&2
    echo "FAIL: symlink, FIFO, socket or device in the study directory" >&2
    exit 1
fi
DIRS_FOUND="$(dir_inventory)"
if [ "$DIRS_FOUND" != "$DIRS_WANT" ]; then
    printf '%s\n' "$DIRS_FOUND" >&2
    echo "FAIL: unexpected directory inventory" >&2
    exit 1
fi
if [ ! -f SHA256SUMS ]; then
    echo "FAIL: SHA256SUMS missing" >&2
    exit 1
fi
if [ -n "$(tail -c 1 SHA256SUMS)" ]; then
    echo "FAIL: SHA256SUMS has no trailing newline" >&2
    exit 1
fi
if LC_ALL=C grep -nvE '^[0-9a-f]{64}  [A-Za-z0-9_./-]+$' SHA256SUMS >&2; then
    echo "FAIL: malformed SHA256SUMS line" >&2
    exit 1
fi
if grep -nE '(^|/)\.\.(/|$)|  \.\.(/|$)|  (.*/)?SHA256SUMS$|  (\.git/|.*/\.git/)' SHA256SUMS >&2; then
    echo "FAIL: forbidden path in SHA256SUMS" >&2
    exit 1
fi
MANIFEST_COUNT="$(wc -l < SHA256SUMS | tr -d ' ')"
if [ "$MANIFEST_COUNT" != "68" ]; then
    echo "FAIL: SHA256SUMS line count $MANIFEST_COUNT != 68" >&2
    exit 1
fi
if ! awk '{print $2}' SHA256SUMS | LC_ALL=C sort -c -u 2>/dev/null; then
    echo "FAIL: SHA256SUMS is not in canonical LC_ALL=C path order, or lists a path twice" >&2
    exit 1
fi
# All scratch files live in one directory, which the EXIT trap removes.
TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/m1_r4.XXXXXX")"
trap 'rm -rf "$TMP_DIR"' EXIT
trap 'exit 130' HUP INT TERM
TMP_FOUND="$TMP_DIR/found"
TMP_LISTED="$TMP_DIR/listed"
SHA_ORIG="$TMP_DIR/SHA256SUMS.orig"
find . -type f ! -path './SHA256SUMS' -print | sed 's|^\./||' | LC_ALL=C sort > "$TMP_FOUND"
awk '{print $2}' SHA256SUMS | LC_ALL=C sort > "$TMP_LISTED"
if ! diff -u "$TMP_LISTED" "$TMP_FOUND" >&2; then
    echo "FAIL: SHA256SUMS file inventory mismatch (missing or unlisted file)" >&2
    exit 1
fi
if ! shasum -a 256 --strict -c SHA256SUMS >/dev/null; then
    echo "FAIL: SHA256SUMS digest mismatch" >&2
    exit 1
fi
# Stage 6 compares against these values, so a later edit cannot reseal itself.
cp SHA256SUMS "$SHA_ORIG"
R4_ORIG_SHA="$(shasum -a 256 r4.sh | awk '{print $1}')"
# Pins every listed file except this script, which cannot contain its own digest.
TREE_SHA="$(grep -v '  r4\.sh$' SHA256SUMS | LC_ALL=C sort -k2 | shasum -a 256 | awk '{print $1}')"
if [ "$TREE_SHA" != "3101b2556d5e0f662ae22f2bf76f7fd6f45ee007be0b0036a396b8f63982c0f9" ]; then
    echo "FAIL: full non-r4.sh tree digest drift: $TREE_SHA" >&2
    exit 1
fi
VERDICT_PRE="$(shasum -a 256 data/m1_verdict.json | awk '{print $1}')"
if [ "$VERDICT_PRE" != "$VERDICT_SHA_PIN" ]; then
    echo "FAIL: data/m1_verdict.json digest mismatch before run: $VERDICT_PRE" >&2
    exit 1
fi
# The path is absolute, since a failure can happen while the script is inside lean/.
trap 'rm -rf "$PHYSICAL_ROOT/lean/.lake" "$TMP_DIR"' EXIT
echo "Manifest PASS ($MANIFEST_COUNT files, bidirectional inventory, tree digest $TREE_SHA)"

echo "[2/6] Running packaging, hygiene, and string-aware Lean token checks..."
if [ -n "$(find . -name '__pycache__' -print)" ]; then
    echo "FAIL: __pycache__ present" >&2
    exit 1
fi
python3 -I -B - <<'PY'
import re
from pathlib import Path

bad_sep, bad_host, bad_bin, bad_lean = [], [], [], []
needles = (b"/" + b"Users/", b"/" + b"home/", b"C:\\" + b"Users\\")
separators = (b"\r", "\u2028".encode("utf-8"), "\u2029".encode("utf-8"))
for p in sorted(Path(".").rglob("*")):
    if not p.is_file():
        continue
    raw = p.read_bytes()
    if any(s in raw for s in separators):
        bad_sep.append(str(p))
    if any(n in raw for n in needles):
        bad_host.append(str(p))
    if b"\x00" in raw:
        bad_bin.append(str(p))


def strip_lean_comments_and_strings(src):
    """Drop nested comments, strings, raw strings and character literals."""
    out = []
    i, n = 0, len(src)
    depth = 0
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue
        prev = src[i - 1] if i > 0 else ""
        prev_is_ident = prev.isalnum() or (prev != "" and prev in "_'!?")
        # Raw strings: r"...", r#"..."#, r##"..."##
        if ch == "r" and not prev_is_ident:
            j = i + 1
            while j < n and src[j] == "#":
                j += 1
            if j < n and src[j] == '"':
                end_tok = '"' + "#" * (j - i - 1)
                k = src.find(end_tok, j + 1)
                if k == -1:
                    raise SystemExit("FAIL: unterminated raw string in Lean source")
                out.append("\n" * src.count("\n", i, k) + " ")
                i = k + len(end_tok)
                continue
        # Character literals: 'a', '\"', '\\', '\x41', '\u0041'
        if ch == "'" and not prev_is_ident:
            if nxt == "\\":
                j = i + 2
                if j < n and src[j] == "x":
                    j += 3
                elif j < n and src[j] == "u":
                    j += 5
                else:
                    j += 1
                if j < n and src[j] == "'":
                    out.append(" ")
                    i = j + 1
                    continue
            elif i + 2 < n and nxt != "\n" and src[i + 2] == "'":
                out.append(" ")
                i += 3
                continue
        if ch == '"':
            i += 1
            while i < n and src[i] != '"':
                step = 2 if src[i] == "\\" else 1
                out.append("\n" * src.count("\n", i, i + step))
                i += step
            out.append(" ")
            i += 1
        elif ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                i += 1
        elif ch == "/" and nxt == "-":
            depth = 1
            i += 2
            out.append(" ")
        else:
            out.append(ch)
            i += 1
    return "".join(out)


banned_all_re = re.compile(
    r"\b(sorry|sorryAx|admit|axiom|native_decide|Float|unsafe|implemented_by|extern|partial|opaque"
    r"|macro_rules|elab_rules|addDecl|set_option)\b|#eval\b"
)
banned_proof_re = re.compile(
    r"\b(macro|syntax|elab|notation3|run_cmd|run_tac|run_meta|initialize|builtin_initialize|csimp|Classical)\b"
)
import_re = re.compile(r"\bimport\b(?:\s+all\b)?\s*(\S*)")
if Path("lean/lean-toolchain").read_text(encoding="utf-8").strip() != "leanprover/lean4:v4.36.0":
    raise SystemExit("FAIL: unexpected lean-toolchain")
LAKEFILE = """name = "abelian_walsh"
version = "0.1.0"
defaultTargets = ["AbelianWalsh"]
moreLeanArgs = ["-DwarningAsError=true", "-DautoImplicit=false"]

[[lean_lib]]
name = "AbelianWalsh"
"""
if Path("lean/lakefile.toml").read_text(encoding="utf-8") != LAKEFILE:
    raise SystemExit("FAIL: lakefile.toml must be the pinned text with -DwarningAsError=true and -DautoImplicit=false")
lean_files = sorted(Path("lean").rglob("*.lean"))
if len(lean_files) != 39:
    raise SystemExit(f"FAIL: expected 39 Lean files, found {len(lean_files)}")
for lp in lean_files:
    stripped = strip_lean_comments_and_strings(lp.read_text(encoding="utf-8"))
    hit = banned_all_re.search(stripped)
    if hit is None and lp.as_posix() != "lean/AbelianWalsh/CheckSignatures.lean":
        hit = banned_proof_re.search(stripped)
        for found in import_re.finditer(stripped):
            if found.group(1).split(".")[0] != "AbelianWalsh":
                hit = found
    if hit is not None:
        bad_lean.append(f"{lp} ({hit.group(0).strip()})")

if bad_sep:
    raise SystemExit("FAIL: CR/LS/PS bytes in " + ", ".join(bad_sep))
if bad_host:
    raise SystemExit("FAIL: hardcoded host path in " + ", ".join(bad_host))
if bad_bin:
    raise SystemExit("FAIL: NUL byte in " + ", ".join(bad_bin))
if bad_lean:
    raise SystemExit("FAIL: banned Lean token in " + ", ".join(bad_lean))
print("Hygiene PASS (39/39 Lean files, 0 banned tokens, 0 host paths, 0 CR/LS/PS, 0 NUL, 0 __pycache__)")
PY

echo "[3/6] Rebuilding the Lean v4.36.0 package from nothing and replaying the kernel, axiom, and signature checks..."
CHECK_OUT="$TMP_DIR/check.out"
SIG_OUT="$TMP_DIR/sig.out"
SIG_LOG="$TMP_DIR/sig.log"
LAKE_LOG="$TMP_DIR/lake.log"
CHECKER_LOG="$TMP_DIR/checker1.log"
CHECKER2_LOG="$TMP_DIR/checker2.log"
CHECKER3_LOG="$TMP_DIR/checker3.log"
cd lean
if ! LEAN_NUM_THREADS=1 lake build >"$LAKE_LOG" 2>&1; then
    cat "$LAKE_LOG" >&2
    echo "FAIL: lake build" >&2
    exit 1
fi
if ! LEAN_NUM_THREADS=1 lake build AbelianWalsh.CheckSignatures >"$LAKE_LOG" 2>&1; then
    cat "$LAKE_LOG" >&2
    echo "FAIL: lake build AbelianWalsh.CheckSignatures" >&2
    exit 1
fi
# The build is finished. The checks below only read it, so they can overlap.
lake env leanchecker --fresh AbelianWalsh >"$CHECKER_LOG" 2>&1 &
CHECKER_PID=$!
lake env leanchecker --fresh AbelianWalsh.Check >"$CHECKER2_LOG" 2>&1 &
CHECKER2_PID=$!
lake env leanchecker --fresh AbelianWalsh.CheckSignatures >"$CHECKER3_LOG" 2>&1 &
CHECKER3_PID=$!
LEAN_OK=1
lake env lean AbelianWalsh/Check.lean >"$CHECK_OUT" 2>"$SIG_LOG" || LEAN_OK=0
if [ "$LEAN_OK" = "1" ]; then
    lake env lean -DwarningAsError=true AbelianWalsh/CheckSignatures.lean >"$SIG_OUT" 2>>"$SIG_LOG" || LEAN_OK=0
fi
CHECKER_OK=1
wait "$CHECKER_PID" || CHECKER_OK=0
wait "$CHECKER2_PID" || CHECKER_OK=0
wait "$CHECKER3_PID" || CHECKER_OK=0
if [ "$LEAN_OK" != "1" ] || [ -s "$SIG_LOG" ]; then
    cat "$CHECK_OUT" "$SIG_OUT" "$SIG_LOG" >&2
    echo "FAIL: Check.lean or CheckSignatures.lean" >&2
    exit 1
fi
if [ "$CHECKER_OK" != "1" ]; then
    cat "$CHECKER_LOG" "$CHECKER2_LOG" "$CHECKER3_LOG" >&2
    echo "FAIL: leanchecker --fresh" >&2
    exit 1
fi
cd ..
CHECK_SHA="$(shasum -a 256 "$CHECK_OUT" | awk '{print $1}')"
SIG_SHA="$(shasum -a 256 "$SIG_OUT" | awk '{print $1}')"
if [ "$CHECK_SHA" != "09ad58169f6cb6036e05668f002534f4c4306f5423ff458ce1ec9225d08a9a8a" ]; then
    echo "FAIL: Check.lean stdout sha256 mismatch: $CHECK_SHA" >&2
    exit 1
fi
if [ "$SIG_SHA" != "917fa9a6ac309afdf30ef843c0f9a210f4e3b5ef85c3d089073e140790f5b8c9" ]; then
    echo "FAIL: CheckSignatures.lean stdout sha256 mismatch: $SIG_SHA" >&2
    exit 1
fi
grep -q "SIGNATURE_AND_AXIOM_AUDIT_PASSED" "$SIG_OUT"
cat "$SIG_OUT"
# The Python verifier refuses a bundle that contains a build directory.
rm -rf lean/.lake
echo "Lean v4.36.0 build + 3 leanchecker --fresh runs + Check + CheckSignatures PASS"

echo "[4/6] Running the exact-Fraction verifier in 3 isolated Python modes (-I -B, -I -O -B, -I -B -W error) and recomputing the verdict..."
OUT1="$TMP_DIR/out1"
OUT2="$TMP_DIR/out2"
OUT3="$TMP_DIR/out3"
ERR1="$TMP_DIR/err1"
ERR2="$TMP_DIR/err2"
ERR3="$TMP_DIR/err3"
VERDICT_LIVE="$TMP_DIR/verdict.live"
VERDICT_ERR="$TMP_DIR/verdict.err"
FAULT_OUT="$TMP_DIR/fault.out"
FAULT_ERR="$TMP_DIR/fault.err"
python3 -I -B src/verify_m1_abelian_walsh.py --require-lean >"$OUT1" 2>"$ERR1" &
PID1=$!
python3 -I -O -B src/verify_m1_abelian_walsh.py --require-lean >"$OUT2" 2>"$ERR2" &
PID2=$!
python3 -I -B -W error src/verify_m1_abelian_walsh.py --require-lean >"$OUT3" 2>"$ERR3" &
PID3=$!
python3 -I -B src/verify_m1_abelian_walsh.py --require-lean --emit-verdict >"$VERDICT_LIVE" 2>"$VERDICT_ERR" &
VERDICT_PID=$!
# Stage 5 collects this run. It only reads the bundle, so it can overlap.
python3 -I -B src/verify_m1_abelian_walsh.py --require-lean --fault-test >"$FAULT_OUT" 2>"$FAULT_ERR" &
FAULT_PID=$!
MODES_OK=1
wait "$PID1" || MODES_OK=0
wait "$PID2" || MODES_OK=0
wait "$PID3" || MODES_OK=0
wait "$VERDICT_PID" || MODES_OK=0
FAULT_OK=1
wait "$FAULT_PID" || FAULT_OK=0
if [ "$MODES_OK" != "1" ] || [ -s "$ERR1" ] || [ -s "$ERR2" ] || [ -s "$ERR3" ] || [ -s "$VERDICT_ERR" ]; then
    cat "$ERR1" "$ERR2" "$ERR3" "$VERDICT_ERR" >&2
    echo "FAIL: nonzero exit or non-empty stderr during 3-mode verification" >&2
    exit 1
fi
diff -u "$OUT1" "$OUT2" >&2
diff -u "$OUT1" "$OUT3" >&2
PY_OUT_SHA="$(shasum -a 256 "$OUT1" | awk '{print $1}')"
if [ "$PY_OUT_SHA" != "0d7c64c850a45d585b88ffd11dc0e789fcf59486d052872e5389d384dffbdcee" ]; then
    echo "FAIL: 3-mode Python stdout sha256 mismatch: $PY_OUT_SHA" >&2
    exit 1
fi
VERDICT_POST="$(shasum -a 256 data/m1_verdict.json | awk '{print $1}')"
if [ "$VERDICT_POST" != "$VERDICT_SHA_PIN" ]; then
    echo "FAIL: data/m1_verdict.json modified during read-only verification" >&2
    exit 1
fi
if ! cmp -s "$VERDICT_LIVE" data/m1_verdict.json; then
    echo "FAIL: data/m1_verdict.json differs from the verdict the verifier computes" >&2
    exit 1
fi
echo "3-mode parity PASS (0 stderr bytes, stdout sha256: $PY_OUT_SHA), stored verdict equals the recomputed one"

echo "[5/6] Running the pinned 241-case planted-fault suite..."
if [ "$FAULT_OK" != "1" ] || [ -s "$FAULT_ERR" ]; then
    cat "$FAULT_ERR" >&2
    echo "FAIL: planted-fault suite" >&2
    exit 1
fi
cat "$FAULT_OUT"
python3 -I -B - "$FAULT_OUT" <<'PY'
import json, sys
from pathlib import Path


def pairs(items):
    """An object in which a key appears twice is refused."""
    out = {}
    for key, value in items:
        if key in out:
            raise SystemExit(f"FAIL: duplicate JSON key {key!r}")
        out[key] = value
    return out


def no_float(token):
    raise SystemExit(f"FAIL: forbidden JSON number {token}")


def load(path):
    text = Path(path).read_text(encoding="utf-8")
    return json.loads(text, object_pairs_hook=pairs, parse_float=no_float, parse_constant=no_float)


d = load(sys.argv[1])
want = {"fault_test": "PASS", "passed": 241, "total": 241, "distinct_codes": 131}
if type(d) is not dict or d.keys() != want.keys() or any(type(d[k]) is not type(want[k]) or d[k] != want[k] for k in want):
    raise SystemExit(f"FAIL: unexpected fault summary {d}")
PY

echo "[6/6] Grading data/m1_verdict.json, running the harness self-test, and rechecking every file..."
HARNESS='import runpy, sys; sys.path.insert(0, "vendor"); sys.argv = ["counterfactual_harness"] + sys.argv[1:]; runpy.run_module("counterfactual_harness", run_name="__main__")'
if ! python3 -I -B -c "$HARNESS" grade data/m1_verdict.json >"$OUT2" 2>"$ERR2" || [ -s "$ERR2" ]; then
    cat "$OUT2" "$ERR2" >&2
    echo "FAIL: harness grade" >&2
    exit 1
fi
python3 -I -B - "$OUT2" "$VERDICT_SHA_PIN" <<'PY'
import json, sys
from pathlib import Path


def pairs(items):
    """An object in which a key appears twice is refused."""
    out = {}
    for key, value in items:
        if key in out:
            raise SystemExit(f"FAIL: duplicate JSON key {key!r}")
        out[key] = value
    return out


def no_float(token):
    raise SystemExit(f"FAIL: forbidden JSON number {token}")


def load(path):
    text = Path(path).read_text(encoding="utf-8")
    return json.loads(text, object_pairs_hook=pairs, parse_float=no_float, parse_constant=no_float)


def same(a, b):
    """Equality that also compares types and key sets at every level, so 1 never stands in for True."""
    if type(a) is not type(b):
        return False
    if type(b) is dict:
        return a.keys() == b.keys() and all(same(a[k], b[k]) for k in b)
    if type(b) is list:
        return len(a) == len(b) and all(same(x, y) for x, y in zip(a, b))
    return a == b


g = load(sys.argv[1])
gates = {
    "decoy_collapse": {"bound": "<= 1/10", "detail": "decoy collapsed", "metric": "0", "passed": True},
    "equivariance": {"bound": "<= 0", "detail": "4 perturbations held", "metric": "0", "passed": True},
    "frame_parity": {"bound": "== 738", "detail": "counts match", "metric": "738", "passed": True},
    "positive_control": {"bound": ">= 9/10", "detail": "control detected", "metric": "1", "passed": True},
}
want = {
    "all_gates_passed": True,
    "eps": "1/20",
    "final_score": "1.000000000000",
    "gates": gates,
    "normalized_slices": {
        "m1_t1_affine_orbits_decided_k_le_5": "1",
        "m1_t2_regular_invariant_matroids": "1",
        "m1_t3_hub_elements": "1",
        "m1_t4_excluded_orbit_reps": "1",
    },
    "schema": "counterfactual_harness.grade.v1",
    "score_is_exact": True,
    "slice_count": 4,
    "slices_above_ceiling": [],
    "smoothed_product": "194481/160000",
    "ungated_score": "1.000000000000",
    "verdict_sha256": sys.argv[2],
}
if not same(g, want):
    raise SystemExit(f"FAIL: unexpected harness grade {g}")
print(f"counterfactual-harness grade PASS (4/4 gates, final_score={g['final_score']})")
PY
# Each symmetry in turn gets the score the verifier measured with the identity
# map in its place. The upstream command line must then give a hard zero.
python3 -I -B - "$OUT1" "$TMP_DIR" <<'PY'
import json, sys
from pathlib import Path


def pairs(items):
    """An object in which a key appears twice is refused."""
    out = {}
    for key, value in items:
        if key in out:
            raise SystemExit(f"FAIL: duplicate JSON key {key!r}")
        out[key] = value
    return out


def no_float(token):
    raise SystemExit(f"FAIL: forbidden JSON number {token}")


def load(path):
    text = Path(path).read_text(encoding="utf-8")
    return json.loads(text, object_pairs_hook=pairs, parse_float=no_float, parse_constant=no_float)


def same(a, b):
    """Equality that also compares types and key sets at every level, so 1 never stands in for True."""
    if type(a) is not type(b):
        return False
    if type(b) is dict:
        return a.keys() == b.keys() and all(same(a[k], b[k]) for k in b)
    if type(b) is list:
        return len(a) == len(b) and all(same(x, y) for x, y in zip(a, b))
    return a == b


ARMS = ("affine_translation_xor", "gl_linear_automorphism", "complement_duality", "abelian_group_automorphism")
summary = load(sys.argv[1])
want = {
    "bundle_files_matched": 68,
    "counterfactual_harness": {"final_score": "1.000000000000", "frames": 738, "vendored_files_verified": 13},
    "documents": "digests and phrases verified",
    "equivariance": {arm: "1/1" for arm in ARMS},
    "identity_substitution": {arm: {"arm_score": "0/1", "final_score": "0.000000000000"} for arm in ARMS},
    "lean": "receipt and tree verified",
    "matched_safe_vs_decoy_pairs": 35,
    "provenance": {
        "ant_router_task_sha256": "963f86c7e590f548b0f9f28ea8eace7e227fbda15e5fd31999f7b04dcbdb4865",
        "tandem_problem_sha256": "b942bc5c843ac602edd3b7133557d19789212498f45ebfae57fdc63426f98a6b",
    },
    "schema": "m1.verification_summary.v1",
    "scope": {
        "theorem1": "all row sets for k <= 5 and types O_3..O_6; k >= 6 is not recomputed here",
        "theorem2": "every abelian 2-group of order at most 16",
        "theorem3": "the K7 and K9 hubs",
        "theorem4": "cyclic and abelian 2-groups of order at most 16",
    },
    "status": "PASS",
    "theorem1": {
        "O_k_determinants": [
            [8, 16],
            [3072, 4096],
            [3758096384, 4294967296],
            [1133367955888714851287040, 1208925819614629174706176],
        ],
        "direct_all_minor_checks_k_le_4": 50,
        "ideals": [
            {"invariant_half": 2, "k": 1, "regular_half": 2},
            {"invariant_half": 5, "k": 2, "regular_half": 5},
            {"invariant_half": 31, "k": 3, "regular_half": 23},
            {"invariant_half": 3307, "k": 4, "regular_half": 607},
        ],
        "minimality_minors_checked": 113,
        "obstruction_equivalence_orbits": 432,
        "orbit_rows": [
            {"k": 1, "orbits": 3, "safe_orbits": 3, "safe_sets": 4},
            {"k": 2, "orbits": 5, "safe_orbits": 5, "safe_sets": 16},
            {"k": 3, "orbits": 10, "safe_orbits": 9, "safe_sets": 200},
            {"k": 4, "orbits": 32, "safe_orbits": 19, "safe_sets": 16184},
            {"k": 5, "orbits": 382, "safe_orbits": 41, "safe_sets": 2598424},
        ],
        "regular_matroids_from_safe_translation_classes": [3, 7, 39, 1199],
        "sporadic_determinants": [
            [64, 128],
            [16384, 32768],
            [1024, 2048],
            [33554432, 67108864],
            [1073741824, 2147483648],
        ],
    },
    "theorem2": {
        "groups_partition_invariant_regular_family_excluded_orbits": [
            ["1", 3, 3, 4, 0, 0],
            ["2", 5, 5, 12, 4, 1],
            ["11", 7, 7, 16, 0, 0],
            ["3", 9, 9, 44, 144, 10],
            ["21", 23, 19, 96, 56, 3],
            ["111", 47, 39, 200, 56, 1],
            ["4", 17, 17, 172, 10880, 119],
            ["31", 135, 51, 544, 736, 15],
            ["22", 331, 107, 1280, 2176, 20],
            ["211", 899, 215, 2536, 2112, 14],
            ["1111", 4979, 1199, 16184, 12896, 4],
        ],
        "pointed_m_invariant_regular_essential_counterexamples": [
            [2, 11, 11, 4, 0],
            [3, 97, 75, 36, 0],
            [4, 20861, 1895, 696, 0],
        ],
        "total_regular": 1671,
    },
    "theorem3": [
        {
            "design_automorphisms": 168,
            "elements": 42,
            "name": "K7_fano",
            "orbit_with_swaps": 42,
            "orbit_without_swaps": 21,
            "rank": 20,
            "rank_formula_trials": 2295,
            "residual_checks": 504,
            "separation_search_states": 127,
        },
        {
            "design_automorphisms": 432,
            "elements": 72,
            "name": "K9_affine",
            "orbit_with_swaps": 72,
            "orbit_without_swaps": 36,
            "rank": 32,
            "rank_formula_trials": 6404,
            "residual_checks": 864,
            "separation_search_states": 1134,
        },
    ],
    "theorem4": {
        "C4_01_gives_U24": True,
        "cyclic_recursion_counts_C4_C8_C16": [4, 144, 10880],
        "excluded_orbit_representatives": 187,
        "transversals_excluded_C4_C8_C16": [4, 16, 256],
    },
}
if not same(summary, want):
    raise SystemExit("FAIL: verifier summary does not match the pinned exact schema and values")
GATES = {
    "decoy_collapse": {"real_score": "1/1", "decoy_score": "0/1", "max_decoy_ratio": "1/10", "chance": "0"},
    "equivariance": {"base_score": "1", "perturbed_scores": {arm: "1/1" for arm in ARMS}, "max_drop": "0", "required": list(ARMS)},
    "positive_control": {"control_score": "1/1", "min_control": "9/10"},
    "frame_parity": {"expected_count": 738, "actual_count": 738},
}
for arm in ARMS:
    verdict = load("data/m1_verdict.json")
    if type(verdict) is not dict or verdict.keys() != {"schema", "eps", "slices", "gates"} or not same(verdict["gates"], GATES):
        raise SystemExit("FAIL: unexpected verdict before the identity substitution")
    verdict["gates"]["equivariance"]["perturbed_scores"][arm] = summary["identity_substitution"][arm]["arm_score"]
    Path(sys.argv[2]).joinpath(f"identity_{arm}.json").write_text(json.dumps(verdict, indent=2) + "\n", encoding="utf-8")
PY
for ARM in affine_translation_xor gl_linear_automorphism complement_duality abelian_group_automorphism; do
    ARM_RC=0
    python3 -I -B -c "$HARNESS" grade "$TMP_DIR/identity_$ARM.json" >"$OUT2" 2>"$ERR2" || ARM_RC=$?
    if [ "$ARM_RC" != "1" ] || [ -s "$ERR2" ]; then
        cat "$OUT2" "$ERR2" >&2
        echo "FAIL: the harness did not fail the identity map for $ARM (exit $ARM_RC)" >&2
        exit 1
    fi
    python3 -I -B - "$OUT2" "$ARM" "$TMP_DIR/identity_$ARM.json" <<'PY'
import hashlib, json, sys
from pathlib import Path


def pairs(items):
    """An object in which a key appears twice is refused."""
    out = {}
    for key, value in items:
        if key in out:
            raise SystemExit(f"FAIL: duplicate JSON key {key!r}")
        out[key] = value
    return out


def no_float(token):
    raise SystemExit(f"FAIL: forbidden JSON number {token}")


def load(path):
    text = Path(path).read_text(encoding="utf-8")
    return json.loads(text, object_pairs_hook=pairs, parse_float=no_float, parse_constant=no_float)


def same(a, b):
    """Equality that also compares types and key sets at every level, so 1 never stands in for True."""
    if type(a) is not type(b):
        return False
    if type(b) is dict:
        return a.keys() == b.keys() and all(same(a[k], b[k]) for k in b)
    if type(b) is list:
        return len(a) == len(b) and all(same(x, y) for x, y in zip(a, b))
    return a == b


g = load(sys.argv[1])
want = {
    "all_gates_passed": False,
    "eps": "1/20",
    "final_score": "0.000000000000",
    "gates": {
        "decoy_collapse": {"bound": "<= 1/10", "detail": "decoy collapsed", "metric": "0", "passed": True},
        "equivariance": {"bound": "<= 0", "detail": "violated by: " + sys.argv[2], "metric": "1", "passed": False},
        "frame_parity": {"bound": "== 738", "detail": "counts match", "metric": "738", "passed": True},
        "positive_control": {"bound": ">= 9/10", "detail": "control detected", "metric": "1", "passed": True},
    },
    "normalized_slices": {
        "m1_t1_affine_orbits_decided_k_le_5": "1",
        "m1_t2_regular_invariant_matroids": "1",
        "m1_t3_hub_elements": "1",
        "m1_t4_excluded_orbit_reps": "1",
    },
    "schema": "counterfactual_harness.grade.v1",
    "score_is_exact": True,
    "slice_count": 4,
    "slices_above_ceiling": [],
    "smoothed_product": "194481/160000",
    "ungated_score": "1.000000000000",
    "verdict_sha256": hashlib.sha256(Path(sys.argv[3]).read_bytes()).hexdigest(),
}
if not same(g, want):
    raise SystemExit(f"FAIL: the identity map for {sys.argv[2]} was not graded zero: {g}")
print(f"identity in place of {sys.argv[2]}: final_score={g['final_score']}, harness exit 1")
PY
done
if ! python3 -I -B -c "$HARNESS" self-test >"$OUT2" 2>"$ERR2"; then
    cat "$OUT2" "$ERR2" >&2
    echo "FAIL: harness self-test" >&2
    exit 1
fi
if grep -vE '^(network isolation: unavailable|[[:space:]]*)$' "$ERR2" >&2; then
    echo "FAIL: unexpected harness self-test stderr" >&2
    exit 1
fi
python3 -I -B - "$OUT2" <<'PY'
import json, sys
from pathlib import Path


def pairs(items):
    """An object in which a key appears twice is refused."""
    out = {}
    for key, value in items:
        if key in out:
            raise SystemExit(f"FAIL: duplicate JSON key {key!r}")
        out[key] = value
    return out


def no_float(token):
    raise SystemExit(f"FAIL: forbidden JSON number {token}")


def load(path):
    text = Path(path).read_text(encoding="utf-8")
    return json.loads(text, object_pairs_hook=pairs, parse_float=no_float, parse_constant=no_float)


CHECK_IDS = {
    "claim_without_prerequisite", "context_cliff_breach", "decoy_does_not_collapse", "frame_count_mismatch",
    "gain_shift_changes_answer", "isolation_claim_is_false", "mirror_flip_changes_answer", "non_regular_file_read",
    "positive_control_missed", "scratch_survives_purge", "staged_input_tampered", "symlink_escape",
    "weak_slice_hidden_by_mean",
}
s = load(sys.argv[1])
ok = (
    type(s) is dict
    and s.keys() == {"all_passed", "checks", "faults_planted", "faults_rejected", "schema"}
    and type(s["schema"]) is str and s["schema"] == "counterfactual_harness.self_test.v1"
    and s["all_passed"] is True
    and type(s["faults_planted"]) is int and s["faults_planted"] == 13
    and type(s["faults_rejected"]) is int and s["faults_rejected"] == 13
    and type(s["checks"]) is dict and len(CHECK_IDS) == 13 and s["checks"].keys() == CHECK_IDS
    and all(
        type(row) is dict
        and row.keys() == {"clean_case_accepted", "fault_rejected"}
        and row["clean_case_accepted"] is True
        and row["fault_rejected"] is True
        for row in s["checks"].values()
    )
)
if not ok:
    raise SystemExit(f"FAIL: unexpected harness self-test {s}")
print("counterfactual-harness self-test PASS (13/13 faults rejected)")
PY

# Final integrity recheck, with the same rules as stage 1. The build directory is already gone.
if [ -e lean/.lake ] || [ -L lean/.lake ]; then
    echo "FAIL: lean/.lake appeared after the build was removed" >&2
    exit 1
fi
SPECIAL="$(special_nodes)"
if [ -n "$SPECIAL" ]; then
    printf '%s\n' "$SPECIAL" >&2
    echo "FAIL: symlink, FIFO, socket or device appeared during the run" >&2
    exit 1
fi
if ! diff -u "$SHA_ORIG" SHA256SUMS >&2; then
    echo "FAIL: SHA256SUMS changed during the run" >&2
    exit 1
fi
R4_POST_SHA="$(shasum -a 256 r4.sh | awk '{print $1}')"
if [ "$R4_POST_SHA" != "$R4_ORIG_SHA" ]; then
    echo "FAIL: r4.sh changed during the run: $R4_POST_SHA" >&2
    exit 1
fi
if ! shasum -a 256 --strict -c "$SHA_ORIG" >/dev/null; then
    echo "FAIL: file contents changed during the run" >&2
    exit 1
fi
find . -type f ! -path './SHA256SUMS' -print | sed 's|^\./||' | LC_ALL=C sort > "$TMP_FOUND"
awk '{print $2}' "$SHA_ORIG" | LC_ALL=C sort > "$TMP_LISTED"
if ! diff -u "$TMP_LISTED" "$TMP_FOUND" >&2; then
    echo "FAIL: file inventory changed during the run" >&2
    exit 1
fi
if [ "$(dir_inventory)" != "$DIRS_WANT" ]; then
    dir_inventory >&2
    echo "FAIL: directory inventory changed during the run" >&2
    exit 1
fi
echo "Post-run integrity PASS ($MANIFEST_COUNT files, r4.sh and SHA256SUMS unchanged)"
echo "ALL_M1_R4_CHECKS_PASSED"
