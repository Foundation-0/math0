#!/bin/sh
set -eu
cd "$(dirname "$0")"

echo "[1/4] Verifying bidirectional SHA256SUMS completeness, exact count, symlink/lake ban, and strict digests..."
if [ -e lean/.lake ] || [ -L lean/.lake ] || find . -path './lean/.lake' -prune -o -type l -print | grep -q .; then
    echo "FAIL: lean/.lake exists or symlink present in bundle" >&2
    exit 1
fi
if grep -nvE '^[0-9a-f]{64}  [A-Za-z0-9_./-]+$' SHA256SUMS; then
    echo "FAIL: malformed SHA256SUMS line" >&2
    exit 1
fi
if grep -nE '(\.\.|/SHA256SUMS$|  \.git/)' SHA256SUMS; then
    echo "FAIL: forbidden path pattern in SHA256SUMS" >&2
    exit 1
fi
manifest_count=$(wc -l < SHA256SUMS | tr -d ' ')
if [ "$manifest_count" != "36" ]; then
    echo "FAIL: expected 36 SHA256SUMS entries, got $manifest_count" >&2
    exit 1
fi
manifest_list=$(awk '{print $2}' SHA256SUMS | LC_ALL=C sort)
disk_list=$(find . -path './lean/.lake' -prune -o ! -type d ! -path './SHA256SUMS' -print | sed 's|^\./||' | LC_ALL=C sort)
if [ "$manifest_list" != "$disk_list" ]; then
    echo "FAIL: SHA256SUMS file inventory does not match disk (excluding lean/.lake)" >&2
    exit 1
fi
shasum -a 256 --strict -c SHA256SUMS
tree_sha=$(grep -v '  r4\.sh$' SHA256SUMS | LC_ALL=C sort -k2 | shasum -a 256 | awk '{print $1}')
if [ "$tree_sha" != "d09714057c603d8cab3896884e5b5cc8d2e2448d5712695b30e6400d4da9b9dc" ]; then
    echo "FAIL: bundle tree digest drift: $tree_sha" >&2
    exit 1
fi
trap 'rm -rf lean/.lake' EXIT

echo "[2/4] Running hygiene checks..."
if find . -maxdepth 6 \( -name "__pycache__" -o -name "*.pyc" \) | grep -q .; then
    echo "FAIL: Python bytecode cache present" >&2
    exit 1
fi
toolchain=$(cat lean/lean-toolchain)
if [ "$toolchain" != "leanprover/lean4:v4.36.0" ]; then
    echo "FAIL: unexpected lean-toolchain: $toolchain" >&2
    exit 1
fi
if ! grep -q -- '-DwarningAsError=true' lean/lakefile.toml; then
    echo "FAIL: missing -DwarningAsError=true in lean/lakefile.toml" >&2
    exit 1
fi
python3 -I -B - <<'PY'
from pathlib import Path
import re

def strip_lean_comments(text: str) -> str:
    out = []
    i = 0
    n = len(text)
    depth = 0
    while i < n:
        if depth == 0 and text[i] == "r":
            j = i + 1
            while j < n and text[j] == "#":
                j += 1
            if j < n and text[j] == '"':
                hashes = j - (i + 1)
                end_delim = '"' + ("#" * hashes)
                out.append(" ")
                k = text.find(end_delim, j + 1)
                i = n if k == -1 else k + len(end_delim)
                continue
        if depth == 0 and text[i] == "'" and i + 1 < n:
            if text[i + 1] == "\\" and i + 3 < n and text[i + 3] == "'":
                out.append(" ")
                i += 4
                continue
            if text[i + 1] != "'" and i + 2 < n and text[i + 2] == "'":
                out.append(" ")
                i += 3
                continue
        if depth == 0 and text[i] == '"':
            out.append(" ")
            i += 1
            while i < n:
                if text[i] == "\\" and i + 1 < n:
                    i += 2
                    continue
                if text[i] == '"':
                    i += 1
                    break
                i += 1
            continue
        if depth == 0 and text[i:i+2] == "--":
            j = text.find("\n", i)
            i = n if j == -1 else j
            continue
        if text[i:i+2] == "/-":
            depth += 1
            i += 2
            continue
        if depth > 0 and text[i:i+2] == "-/":
            depth -= 1
            i += 2
            continue
        if depth == 0:
            out.append(text[i])
        i += 1
    return "".join(out)

banned_lean = re.compile(
    r"\b(?:sorry|sorryAx|admit|axiom|native_decide|Float|unsafe|implemented_by|"
    r"extern|partial|set_option|macro_rules|elab_rules|elab|syntax|addDecl|opaque)\b"
)
import_lean_or_std = re.compile(r"^\s*import\s+(?:Lean|Std)\b", re.MULTILINE)
hash_eval = re.compile(r"#eval\b")
macro_tok = re.compile(r"\bmacro\b")
allowed_ring_macro = (
    'macro "ring_in" "[" xs:term,* "]" : tactic =>\n'
    '  `(tactic| exact ring_sound [$xs,*] (by decide +kernel))'
)

lean_targets = sorted(
    p for p in Path("lean").rglob("*.lean") if ".lake" not in p.parts
)
if len(lean_targets) != 12:
    raise SystemExit(f"FAIL: expected 12 .lean files, found {len(lean_targets)}")

for lp in lean_targets:
    raw_text = lp.read_text(encoding="utf-8")
    code = strip_lean_comments(raw_text)
    hit = banned_lean.search(code)
    if hit:
        raise SystemExit(f"FAIL: banned Lean token {hit.group(0)!r} in {lp}")
    if lp != Path("lean/CheckSignatures.lean") and import_lean_or_std.search(code):
        raise SystemExit(f"FAIL: forbidden 'import Lean/Std' in proof file {lp}")
    if lp != Path("lean/CheckSignatures.lean") and hash_eval.search(code):
        raise SystemExit(f"FAIL: forbidden '#eval' in proof file {lp}")
    if lp == Path("lean/TaletskiiFugacity/OrderedRing.lean"):
        if raw_text.count(allowed_ring_macro) != 1:
            raise SystemExit("FAIL: expected exact reflective ring_in macro in OrderedRing.lean")
        stripped_without_ring = strip_lean_comments(raw_text.replace(allowed_ring_macro, "", 1))
        if macro_tok.search(stripped_without_ring):
            raise SystemExit(f"FAIL: unauthorized 'macro' token in {lp}")
    else:
        if macro_tok.search(code):
            raise SystemExit(f"FAIL: unauthorized 'macro' token in {lp}")

bad_crlf = []
bad_host = []
bad_sep = []
needles = (b"/" + b"Users/", b"/" + b"home/", b"C:\\" + b"Users\\")
for p in sorted(Path(".").rglob("*")):
    if ".lake" in p.parts or not p.is_file():
        continue
    raw = p.read_bytes()
    if b"\r" in raw:
        bad_crlf.append(str(p))
    if any(n in raw for n in needles):
        bad_host.append(str(p))
    if b"\xe2\x80\xa8" in raw or b"\xe2\x80\xa9" in raw:
        bad_sep.append(str(p))
if bad_crlf:
    raise SystemExit("FAIL: CRLF bytes in " + ", ".join(bad_crlf))
if bad_host:
    raise SystemExit("FAIL: hardcoded host path in " + ", ".join(bad_host))
if bad_sep:
    raise SystemExit("FAIL: Unicode line separator in " + ", ".join(bad_sep))
print("Hygiene PASS (12 .lean files, 0 banned Lean tokens, 0 host leaks, 0 CRLF, 0 U+2028/U+2029, 0 __pycache__, 0 symlinks)")
PY

echo "[3/4] Running pure-Init Lean 4.36.0 build, fresh kernel, strict signature/axiom audit, and receipt..."
(
    cd lean
    export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
    lake build
    lake env leanchecker --fresh TaletskiiFugacity
    lake env lean -DwarningAsError=true CheckSignatures.lean
    tmp_ax=$(mktemp "${TMPDIR:-/tmp}/f0d1_axioms.XXXXXX")
    trap 'rm -f "$tmp_ax"' EXIT
    lake env lean TaletskiiFugacity.lean > "$tmp_ax"
    diff -u taletskii_axioms_receipt.txt "$tmp_ax"
)
echo "Lean 4.36.0 + leanchecker --fresh + CheckSignatures + axiom receipt PASS"

echo "[4/4] Running 3-mode isolated Python verifier, counterfactual harness, and Aletheia fault suite..."
./python/verify_all.sh
if find . -maxdepth 6 \( -name "__pycache__" -o -name "*.pyc" \) | grep -q .; then
    echo "FAIL: Python bytecode cache created during verification" >&2
    exit 1
fi
shasum -a 256 --strict -c SHA256SUMS >/dev/null

echo "ALL_R4_CHECKS_PASSED"
