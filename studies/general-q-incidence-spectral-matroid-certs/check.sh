#!/usr/bin/env bash
set -euo pipefail
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LEAN_NUM_THREADS=1
cd -- "$(dirname -- "$0")"
work=$(mktemp -d "$PWD/.check.XXXXXXXX")
trap 'rm -r -- "$work"' EXIT

oracle=python/verify_general_q_matroid.py
python3 -I -B "$oracle" > "$work/normal"
python3 -I -O -B "$oracle" > "$work/optimized"
python3 -I -B -W error "$oracle" > "$work/warnings"
cmp "$work/normal" "$work/optimized"
cmp "$work/normal" "$work/warnings"
cat "$work/normal"

flags=(-std=c11 -Wall -Wextra -Werror -pedantic)
source_file=src/general_q_matroid_cert.c
"${CC:-cc}" "${flags[@]}" -O3 "$source_file" -o "$work/fast"
"${CC:-cc}" "${flags[@]}" -O1 -g -fsanitize=address,undefined "$source_file" -o "$work/san"
export UBSAN_OPTIONS=halt_on_error=1 ASAN_OPTIONS=halt_on_error=1
for variant in fast san; do
    "$work/$variant" > "$work/$variant.json"
    cmp certificate.json "$work/$variant.json"
done
"$work/fast" --bench

# Independently check the small plane and polynomial rows in signed 64 bits.
rows=()
for q in 2 3 4 5 7 17; do
    cube=$((q*q*q))
    v=$((q*q+q+1))
    gap=$(((q+1)*(q+1)-q))
    poly=$((cube*(cube+1)))
    ((gap == v && poly == q**6+q**3))
    rows+=("[$q,$gap,$gap,$v,0,0,$poly,$poly]")
done
((poly == 24142482))
(
    IFS=,
    grep -Fq -- "\"rounding\":[${rows[*]}," certificate.json
)

mkdir "$work/lean"
cp lean/{GeneralQIncidenceMatroidCert.lean,lean-toolchain,lakefile.toml} "$work/lean/"
cd "$work/lean"
flock "${LEAN_BUILD_LOCK:-/tmp/lean_build.lock}" python3 -I -B - <<'PY'
import os
from pathlib import Path
import re
import resource
import subprocess

def run(*command):
    result = subprocess.run(command, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True)
    if result.returncode:
        raise SystemExit(result.stdout or f"failed with status {result.returncode}")
    rss = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    if not 0 < rss < 250*1024:
        raise SystemExit(f"memory budget exceeded at {rss} KiB")
    return result.stdout

source = Path("GeneralQIncidenceMatroidCert.lean").read_text()
names = re.findall(r"^theorem (\w+)", source, re.M)
queries = re.findall(r"^#print axioms (\S+)", source, re.M)
log = run("lake", "build")
clean = re.findall(r"'([^']+)' does not depend on any axioms", log)
if (len(names) < 65 or len(set(queries)) != len(names)
        or sorted(names) != sorted(q.split(".")[-1] for q in queries)
        or sorted(clean) != sorted(queries) or "depends on axioms" in log):
    raise SystemExit(log)
os.environ["LEAN_PATH"] = str(Path.cwd() / ".lake/build/lib/lean")
checker = Path.home() / ".local/bin/leanchecker"
run(str(checker) if checker.is_file() else "leanchecker", "--fresh")
print(f"{len(names)} theorems with empty axiom sets, fresh replay passed")
print(f"Build and replay peak {resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss} KiB")
PY
