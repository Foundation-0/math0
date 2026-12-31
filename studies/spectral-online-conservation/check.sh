#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
modules=(Circle Bands Window Radical Census Helicoid Flow PrimeBands Aperture)
root="${XDG_CACHE_HOME:-$HOME/.cache}/spectral-online-conservation"
mkdir -p "$root"
work=$(mktemp -d "$root/run.XXXXXXXX")
export LEAN_PATH="$work"
echo "Build and reports in $work"
lean --version | grep -F 'version 4.36.0,'
for mod in "${modules[@]}"; do
    lean -DwarningAsError=true -o "$work/$mod.olean" "$mod.lean" | tee "$work/$mod.axioms"
done
python3 -I -B - "$work" "${modules[@]}" <<'PY'
import re
import sys
from pathlib import Path

work = Path(sys.argv[1])
modules = sys.argv[2:]
allowed = {"propext", "Classical.choice", "Quot.sound"}
if set(modules) != {p.stem for p in Path(".").glob("*.lean")}:
    raise SystemExit("Module list disagrees with sources")
count = 0
for mod in modules:
    body = Path(mod + ".lean").read_text()
    names = [mod+"."+x for x in re.findall(r"^theorem (\w+)", body, re.M)]
    commands = re.findall(r"^#print axioms (\S+)$", body, re.M)
    found = []
    for line in (work / (mod+".axioms")).read_text().splitlines():
        m = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", line)
        if not m or set(m[2].split(", ")) - allowed:
            raise SystemExit(line)
        found.append(m[1])
    if not names or names != commands or found != names:
        raise SystemExit("Incomplete theorem audit for " + mod)
    count += len(names)
print("Audited", count, "theorems across", len(modules), "modules")
PY
printf '%s\n' "${modules[@]}" | xargs -n 1 -P "${JOBS:-1}" bash -ec '
    leanchecker -v "$1"
    leanchecker --fresh "$1"
    echo "Both replays passed for $1"
' replay
python3 -I -B verify.py > "$work/base"
python3 -I -O -B verify.py > "$work/optimized"
python3 -I -B -W error verify.py > "$work/strict"
cmp "$work/base" "$work/optimized"
cmp "$work/base" "$work/strict"
cat "$work/base"
sha256sum "$work/base" "$work/optimized" "$work/strict"
