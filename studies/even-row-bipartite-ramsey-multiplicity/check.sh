#!/usr/bin/env bash
# Replays the README Reproduction block and ties manifest.json to the files.
# Requires Lean 4.36.0 (lean, leanchecker) and Python 3.10+.
set -euo pipefail
cd "$(dirname "$0")"
lean --version | grep -Fq "version 4.36.0"

# Manifest hashes of the checked-in files and the theorem list.
python3 -I -B - <<'PY'
import hashlib, json, re
from pathlib import Path
m = json.loads(Path("manifest.json").read_text())
for name, digest in m["files"].items():
    got = hashlib.sha256(Path(name).read_bytes()).hexdigest()
    assert got == digest, (name, got, digest)
src = Path("EvenRowBipartiteRamsey.lean").read_text()
assert not re.search(r"\b(sorry|admit|axiom|native_decide|partial|unsafe|opaque)\b", src), "forbidden construct"
assert m["theorem_count"] == len(m["theorems"]) == 68
# manifest theorem names must match the source declarations (compared by last name component, as names repeat across namespaces)
decl = re.findall(r"^theorem\s+(\S+)", src, re.M)
assert len(decl) == 68, len(decl)
assert sorted(n.split(".")[-1] for n in m["theorems"]) == sorted(decl)
print("manifest ok")
PY

build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
cp EvenRowBipartiteRamsey.lean manifest.json "$build/"
(
  cd "$build"
  export LEAN_PATH="$PWD"
  lean -j3 -DwarningAsError=true -o EvenRowBipartiteRamsey.olean EvenRowBipartiteRamsey.lean
  python3 -I -B - <<'PY' > Audit.lean
import json
from pathlib import Path
print("import EvenRowBipartiteRamsey")
for name in json.loads(Path("manifest.json").read_text())["theorems"]:
    print("#print axioms", name)
PY
  lean -DwarningAsError=true Audit.lean > audit.txt
  # only propext, Classical.choice, Quot.sound allowed
  if grep -E "depends on axioms" audit.txt | grep -Ev "^.*\[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$"; then
    echo "unexpected axiom" >&2; exit 1
  fi
  test "$(grep -c "axioms" audit.txt)" -ge 1
  leanchecker -v EvenRowBipartiteRamsey
  leanchecker --fresh -v EvenRowBipartiteRamsey
)
python3 -I -B verify_even_row_bipartite_ramsey.py > "$build/normal"
python3 -I -O -B verify_even_row_bipartite_ramsey.py > "$build/optimized"
python3 -I -B -W error verify_even_row_bipartite_ramsey.py > "$build/strict"
cmp "$build/normal" "$build/optimized"
cmp "$build/normal" "$build/strict"
want=$(python3 -I -B -c 'import json;print(json.load(open("manifest.json"))["python_verification"]["stdout_sha256"])')
got=$(sha256sum "$build/normal" | cut -d' ' -f1)
test "$want" = "$got"
echo "all checks passed"
