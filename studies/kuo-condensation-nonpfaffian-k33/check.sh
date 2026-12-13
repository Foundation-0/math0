#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
work=$(mktemp -d "$PWD/.check.XXXXXXXX")
trap 'rm -r -- "$work"' EXIT

# Independent small-integer cross-check by the six Leibniz products.
# All intermediates here are bounded by six, apart from masks and counters.
declare -a entries values
negative=0 zero=0 positive=0 bound=0
for ((mask=0; mask<1<<9; mask++)); do
    for ((i=0; i<9; i++)); do
        entries[i]=$((1 - 2*((mask >> i) & 1)))
    done
    read -r a b c d e f g h i <<< "${entries[*]}"
    value=$((a*e*i + b*f*g + c*d*h - c*e*g - b*d*i - a*f*h))
    values[mask]=$value
    if ((mask == 0)); then
        perm=$((a*e*i + b*f*g + c*d*h + c*e*g + b*d*i + a*f*h))
    fi
    if ((value > bound)); then bound=$value; fi
    case "$value" in
        -4) ((++negative)) ;;
         0) ((++zero)) ;;
         4) ((++positive)) ;;
         *) exit 1 ;;
    esac
done
(
    IFS=,
    printf '"signings":[%s],\n' "${values[*]}"
    printf '"histogram":[%d,%d,%d,%d,%d],\n' "$perm" "$bound" "$negative" "$zero" "$positive"
) > "$work/shell"
sed -n '2,3p' certificate.json > "$work/signings"
cmp "$work/shell" "$work/signings"

oracle=python/verify_kuo_k33.py
python3 -I -B "$oracle" > "$work/reference"
python3 -I -O -B "$oracle" > "$work/optimized"
python3 -I -B -W error "$oracle" > "$work/warnings"
cmp "$work/reference" "$work/optimized"
cmp "$work/reference" "$work/warnings"
python3 -I -B "$oracle" --emit > "$work/python.json"
cmp certificate.json "$work/python.json"
sha256sum -c certificate.sha256

flags=(-std=c11 -Wall -Wextra -Werror -pedantic)
"${CC:-cc}" "${flags[@]}" -O3 src/kuo_k33_cert.c -o "$work/fast"
"${CC:-cc}" "${flags[@]}" -O1 -g -fsanitize=address,undefined src/kuo_k33_cert.c -o "$work/san"
export UBSAN_OPTIONS=halt_on_error=1
for binary in fast san; do
    "$work/$binary" > "$work/$binary.txt"
    cmp "$work/reference" "$work/$binary.txt"
    "$work/$binary" --emit > "$work/$binary.json"
    cmp certificate.json "$work/$binary.json"
done
"$work/fast" --bench > "$work/bench"
cmp "$work/reference" "$work/bench"
cat "$work/reference"

# Exercise both file readers with rehashed forgeries in an isolated directory.
mkdir "$work/python"
cp "$oracle" "$work/python/"
python3 -I -B - "$work" <<'PY'
import hashlib
import json
from pathlib import Path
import subprocess
import sys

work = Path(sys.argv[1])
raw = Path("certificate.json").read_bytes()
target = work / "certificate.json"
commands = [[sys.executable, "-I", "-B", "python/verify_kuo_k33.py"], ["./fast"]]

def trial(data, valid):
    target.write_bytes(data)
    digest = hashlib.sha256(data).hexdigest() + "  certificate.json\n"
    (work / "certificate.sha256").write_text(digest, encoding="ascii")
    for command in commands:
        result = subprocess.run(command, cwd=work, capture_output=True)
        if result.returncode != (0 if valid else 1):
            raise SystemExit(f"unexpected status from {command}: {result.stderr!r}")
        if not valid and b"certificate mismatch" not in result.stderr:
            raise SystemExit(f"wrong rejection reason from {command}: {result.stderr!r}")

trial(raw, True)
sections = raw.splitlines()
count = 0
for i, line in enumerate(sections):
    if not line.startswith(b'"') or line.startswith((b'"histogram"', b'"rounding"')):
        continue
    # Change the last ten integer tokens of each section, one at a time.
    positions = [k for k, c in enumerate(line) if 48 <= c <= 57 and line[k+1:k+2] in (b',', b']')]
    for k in positions[-10:]:
        changed = line[:k] + (b'8' if line[k] == 57 else bytes([line[k]+1])) + line[k+1:]
        data = b'\n'.join(sections[:i] + [changed] + sections[i+1:]) + b'\n'
        if json.loads(data) == json.loads(raw):
            raise SystemExit("ineffective edit")
        trial(data, False)
        count += 1
if count < 80:
    raise SystemExit("too few file mutations")
print(f"Both readers rejected all {count} rehashed files")
PY

mkdir "$work/lean"
cp lean/{Kuo.lean,lakefile.toml,lean-toolchain,lake-manifest.json} "$work/lean/"
cd "$work/lean"
export LEAN_NUM_THREADS=1
if ! lake build > build.log 2>&1; then
    cat build.log >&2
    exit 1
fi
export LEAN_PATH="$PWD/.lake/build/lib/lean"
python3 -I -B - <<'PY'
from pathlib import Path
import re
import resource
import subprocess

source = Path("Kuo.lean").read_text()
log = Path("build.log").read_text()
names = re.findall(r"^theorem (\w+)", source, re.M)
queries = re.findall(r"^#print axioms (\S+)", source, re.M)
clean = re.findall(r"'([^']+)' does not depend on any axioms", log)
if (len(names) < 40 or sorted(names) != sorted(q.split(".")[-1] for q in queries)
        or sorted(queries) != sorted(clean) or "depends on axioms:" in log):
    raise SystemExit(log)
print(f"{len(clean)} theorems with empty axiom sets")
checker = Path.home() / ".local/bin/leanchecker"
subprocess.run([str(checker) if checker.is_file() else "leanchecker", "--fresh"], check=True)
rss = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
print(f"Fresh kernel replay passed, peak RSS {rss} KiB")
if not 0 < rss < 200*1024:
    raise SystemExit("fresh replay exceeded memory budget")
PY
