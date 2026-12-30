#!/bin/bash
# Check both the output and the process status of every mode.
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES=""
PY=/usr/bin/python3
TMP=$(mktemp -d "$PWD/r4.XXXXXXXX")
trap 'rm -rf -- "$TMP"' EXIT
scripts=(verify_conjectures_exact.py mutate_conjectures_exact.py independent_recheck.py)
run_r4_mode() {
    local mode=$1 script=$2 rc=0 path="$TMP/$1.$2"
    shift 2
    if [[ "$mode" == 3 ]]; then export LC_ALL=C; fi
    "$PY" "$@" "$script" > "$path.out" 2> "$path.err" || rc=$?
    printf '%s\n' "$rc" > "$path.rc"
}
for s in "${scripts[@]}"; do
    run_r4_mode 0 "$s" -I -B & p0=$!
    run_r4_mode 1 "$s" -I -O -B & p1=$!
    run_r4_mode 2 "$s" -I -B -W error & p2=$!
    run_r4_mode 3 "$s" -I -B & p3=$!
    for pid in "$p0" "$p1" "$p2" "$p3"; do wait "$pid"; done
done
"$PY" -I -B -W error - "$TMP" "${scripts[@]}" <<'PY'
import hashlib
import json
from pathlib import Path
import sys

modes = ["-I -B", "-I -O -B", "-I -B -W error",
         'CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C -I -B']
expected = ["ACCEPT: all 14 checks passed",
            "SUMMARY mutants=346 killed=346 survived=0 crashed=0 baseline=ACCEPT", "ACCEPT"]
runs = []
ok = True
for script, end in zip(sys.argv[2:], expected, strict=True):
    for i, label in enumerate(modes):
        prefix = str(Path(sys.argv[1]).joinpath(str(i)+"."+script))
        rc = int(Path(prefix+".rc").read_bytes())
        data = Path(prefix+".out").read_bytes()
        err = Path(prefix+".err").stat().st_size
        last = (data.splitlines() or [b""])[-1].decode("utf-8", errors="replace")
        if i == 0:
            baseline = data
        same = baseline == data
        ok = ok and same and rc == err == 0 and last == end
        runs.append(dict(script=script, mode=label, rc=rc, stderr_bytes=err,
                         stdout_sha256=hashlib.sha256(data).hexdigest(),
                         identical_to_mode0=same, last_line=last))
ok = ok and len(runs) == 12
report = dict(interpreter=sys.version.split()[0], runs=runs, all_rc0_no_stderr_identical=ok)
text = json.dumps(report, separators=(",", ":"))
Path("R4.json").write_text(text+"\n", encoding="ascii")
print(text)
sys.exit(0 if ok else 1)
PY
