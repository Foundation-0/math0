#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
case "$(lean --version)" in
  "Lean (version 4.36.0,"*) ;;
  *) echo "Lean 4.36.0 required" >&2; exit 1 ;;
esac
work=$(mktemp -d "${TMPDIR:-.}/erdos700.XXXXXXXX")
work=$(cd "$work" && pwd)
trap 'rm -rf -- "$work"' EXIT
export LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}"

for mod in Erdos700 Examples700 Five Triples; do
  lean -DwarningAsError=true -j2 -o "$work/$mod.olean" "$mod.lean" | tee -a "$work/reports"
done
python3 -I -B - "$work/reports" <<'PY'
from pathlib import Path
import re
import sys

modules = (("Erdos700", "Erdos700"), ("Examples700", "Erdos700"),
           ("Five", "Erdos700.Five"), ("Triples", "Erdos700.Triples"))
public = [ns + "." + name for mod, ns in modules
          for name in re.findall(r"^theorem (\S+)", Path(mod + ".lean").read_text(encoding="utf-8"), re.M)]
reports = Path(sys.argv[1]).read_text(encoding="utf-8").splitlines()
allowed = {"propext", "Classical.choice", "Quot.sound"}
if len(public) != 36 or len(reports) != len(public):
    raise SystemExit("Unexpected theorem count")
for name, line in zip(public, reports):
    match = re.fullmatch(r"'([^']+)' depends on axioms: \[(.*)\]", line)
    if not match or match[1] != name or not set(match[2].split(", ")) <= allowed:
        raise SystemExit(line)
print("Checked all 36 public theorem reports")
PY

for mod in Erdos700 Examples700 Five Triples; do
  "$HOME/.local/bin/leanchecker" -v "$mod"
  echo "$mod replay with imports passed"
  "$HOME/.local/bin/leanchecker" --fresh "$mod"
  echo "$mod fresh replay passed"
done

python3 -I -B verify.py > "$work/first"
python3 -I -O -B verify.py > "$work/second"
python3 -I -B -W error verify.py > "$work/third"
cmp "$work/first" "$work/second"
cmp "$work/first" "$work/third"
cat "$work/first"
sha256sum < "$work/first"
