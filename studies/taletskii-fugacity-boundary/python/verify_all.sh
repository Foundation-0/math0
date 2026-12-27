#!/bin/sh
set -eu

cd "$(CDPATH='' cd "$(dirname "$0")" && pwd)"
scratch=$(mktemp -d "${TMPDIR:-/tmp}/f0d1-verify.XXXXXXXX")
trap 'rm -rf "$scratch"' EXIT
trap 'exit 1' HUP INT TERM

verdict=verdict_f0d1_fugacity.json
cp "$verdict" "$scratch/verdict.expected"

run_mode() {
    mode=$1
    shift
    if ! python3 "$@" f0d1_fault_suite.py >"$scratch/$mode.stdout" 2>"$scratch/$mode.stderr"; then
        cat "$scratch/$mode.stderr" >&2
        echo "$mode failed" >&2
        exit 1
    fi
    if [ -s "$scratch/$mode.stderr" ]; then
        cat "$scratch/$mode.stderr" >&2
        echo "$mode wrote to stderr" >&2
        exit 1
    fi
    cmp "$scratch/verdict.expected" "$verdict"
}

run_mode isolated -I -B
run_mode optimized -I -O -B
run_mode warnings_as_errors -I -B -W error
cmp "$scratch/isolated.stdout" "$scratch/optimized.stdout"
cmp "$scratch/isolated.stdout" "$scratch/warnings_as_errors.stdout"
if find . -name "__pycache__" -o -name "*.pyc" | grep -q .; then
    echo "bytecode cache generated during verify_all.sh" >&2
    exit 1
fi

python3 -I -B - "$scratch/isolated.stdout" <<'PY'
from hashlib import sha256
import json
from pathlib import Path
import sys

raw = Path(sys.argv[1]).read_bytes()
report = json.loads(raw)
faults = report["faults"]
fugacity = report["fugacity"]
harness = fugacity["harness"]

checks = (
    ("planted_faults", faults["planted_faults"], 77),
    ("clean_twins", faults["clean_twins"], 77),
    ("distinct_error_codes", faults["distinct_error_codes"], 41),
    ("suite_frames", fugacity["suite_frames"], 23896),
    ("census_total", fugacity["census_total"], 336535),
    ("helper_pins", fugacity["helper_pins"], 11),
    ("final_score", harness["final_score"], "1.000000000000"),
)
for label, actual, expected in checks:
    if type(actual) is not type(expected) or actual != expected:
        sys.exit(f"{label} drift: expected {expected!r}, observed {actual!r}")
if len(harness["gates"]) != 4 or not all(type(gate["passed"]) is bool and gate["passed"] for gate in harness["gates"].values()):
    sys.exit("expected four passing gates")

print("PASS: three modes produced identical stdout and verdict bytes with empty stderr")
for label, actual, _ in checks:
    print(f"{label}={actual}")
print(f"stdout_sha256={sha256(raw).hexdigest()}")
PY
