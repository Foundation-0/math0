#!/usr/bin/env bash
set -euo pipefail
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
cd -- "$(dirname -- "$0")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
export TMPDIR="$work"

verify=python/verify_circulant_bh.py
python3 -I -B "$verify" > "$work/summary"
python3 -I -O -B "$verify" > "$work/optimized"
python3 -I -B -W error "$verify" > "$work/warnings"
cmp "$work/summary" "$work/optimized"
cmp "$work/summary" "$work/warnings"
python3 -I -B "$verify" --emit > "$work/python.json"
cmp certificate.json "$work/python.json"
sha256sum -c certificate.sha256
cat "$work/summary"

flags=(-std=c11 -Wall -Wextra -Werror -pedantic)
source_file=src/circulant_bh_cert.c
"${CC:-cc}" "${flags[@]}" -O3 "$source_file" -o "$work/fast"
"${CC:-cc}" "${flags[@]}" -O1 -g -fsanitize=address,undefined "$source_file" -o "$work/san"
export UBSAN_OPTIONS=halt_on_error=1
for name in fast san; do
    "$work/$name" > "$work/$name.summary"
    cmp "$work/summary" "$work/$name.summary"
    "$work/$name" --emit > "$work/$name.json"
    cmp "$work/python.json" "$work/$name.json"
done
"$work/fast" --bench > "$work/bench"
cmp "$work/summary" "$work/bench"
python3 -I -B python/test_mutations.py "$work/fast"

mkdir "$work/lean"
cp lean/{CirculantButsonHadamard.lean,lean-toolchain,lake-manifest.json,lakefile.toml} "$work/lean/"
cd "$work/lean"
export LEAN_NUM_THREADS=1
if ! flock "${LEAN_BUILD_LOCK:-/tmp/lean_build.lock}" lake build > build.log 2>&1; then
    cat build.log >&2
    exit 1
fi
python3 -I -B - <<'PY'
from pathlib import Path
import re

source = Path("CirculantButsonHadamard.lean").read_text()
log = Path("build.log").read_text()
if re.search(r"\b(sorry|admit|axiom|native_decide)\b", source):
    raise SystemExit("forbidden declaration or proof escape")
names = []
namespace = []
for line in source.splitlines():
    if line.startswith("namespace "):
        namespace.append(line.split()[1])
    elif line.startswith("end "):
        if namespace.pop() != line.split()[1]:
            raise SystemExit("namespace mismatch")
    elif line.startswith("theorem "):
        names.append(".".join(namespace + [line.split()[1]]))
queries = re.findall(r"^#print axioms (\S+)$", source, re.M)
verified = re.findall(r"'([^']+)' does not depend on any axioms", log)
if (namespace or len(set(names)) < 40 or names != queries or sorted(queries) != sorted(verified)
        or "depends on axioms" in log or "sorry" in log):
    raise SystemExit("failed axiom audit\n"+log)
print(f"{len(verified)} named theorems with empty axiom sets")
PY
export LEAN_PATH="$PWD/.lake/build/lib/lean"
flock "${LEAN_BUILD_LOCK:-/tmp/lean_build.lock}" python3 -I -B - <<'PY'
import resource
import subprocess
import time

start = time.monotonic_ns()
subprocess.run(["leanchecker", "--fresh"], check=True)
elapsed = (time.monotonic_ns()-start)//1000000
rss = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
print(f"Fresh kernel replay passed in {elapsed} ms, peak RSS {rss} KiB")
if not 0 < rss < 250*1024:
    raise SystemExit("fresh replay exceeded memory budget")
PY

