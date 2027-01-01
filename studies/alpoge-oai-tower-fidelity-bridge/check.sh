#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES="" WEIGHTS=0 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
export PYTHONDONTWRITEBYTECODE=1 LC_ALL=C
d=$(mktemp -d)
trap 'rm -r "$d"' EXIT
python3 -I -B verify.py --export "$d" > "$d/verification.json"
python3 -I -O -B verify.py > "$d/optimised.json"
python3 -I -B -W error verify.py > "$d/warnings.json"
cmp "$d/verification.json" "$d/optimised.json"
cmp "$d/verification.json" "$d/warnings.json"
(cd "$d" && sha256sum verification.json records.txt expected.jsonl)
(cd "$d" && sha256sum --check -) < data/SHA256SUMS

compile=("${CC:-gcc}" -std=c11 -Wall -Wextra -Werror src/alpoge_oai_tower_cert.c -lm)
"${compile[@]}" -O3 -o "$d/fast"
"${compile[@]}" -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all \
    -fno-omit-frame-pointer -no-pie -o "$d/sanitised"
for exe in fast sanitised; do
    "$d/$exe" < "$d/records.txt" > "$d/$exe.jsonl"
    cmp "$d/expected.jsonl" "$d/$exe.jsonl"
    # Malformed and out-of-range records are protocol errors, exit status 2.
    for invalid in 'T 0 0 -1' 'D 340282366920938463463374607431768211456' \
                   'Q 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14' 'S 1x'; do
        status=0
        "$d/$exe" <<< "$invalid" || status=$?
        test "$status" = 2
    done
done
"$d/fast" --bench < "$d/bench.txt" | tee "$d/benchmark"
# The equality check fails the run. Throughput is only printed: it depends on the machine.
awk '$1 != $3 {exit 1}' "$d/benchmark"

module=AlpogeOaiTowerBridge
cp lean/"$module.lean" lean/lean-toolchain "$d/"
cd "$d"
export LEAN_PATH=.
timer=${TIME_BIN:-/usr/bin/time}
checker=${LEANCHECKER:-$(command -v leanchecker)}
"$timer" -v -o compile.time lean -j1 -o "$module.olean" "$module.lean" > axioms
sed -n "s/^theorem \([a-z_0-9]*\).*/'$module.\1' does not depend on any axioms/p" \
    "$module.lean" > expected
test -s expected
diff -u expected axioms
printf '%s theorems, all axiom lists empty\n' "$(wc -l < axioms)"
"$timer" -v -o checker.time "$checker" --fresh AlpogeOaiTowerBridge
for stage in compile checker; do
    awk -v stage="$stage" '/Maximum resident set size/ {rss=$NF}
        END {print stage, rss, "KiB peak RSS"; if (!rss || rss >= 256000) exit 1}' "$stage.time"
done
