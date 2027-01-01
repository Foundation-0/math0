#!/usr/bin/env bash
set -euo pipefail
export CUDA_VISIBLE_DEVICES=""
cd -- "$(dirname -- "$0")"
python_exe="${PYTHON:-$(command -v python3)}"
scratch="$(mktemp -d ./.replay-XXXXXXXX)"
trap 'rm -rf -- "$scratch"' EXIT
verify_mode() {
    local mode="$1"
    shift
    "$python_exe" "$@" verify_exact.py > "$scratch/$mode.txt"
    "$python_exe" "$@" verify_exact.py --hall-table > "$scratch/$mode.tsv"
    cmp "$scratch/$mode.tsv" hall_slack.tsv
    printf '%s %s PASS\n' "$mode" "$*"
}
verify_mode default -I -B
verify_mode optimized -I -O -B
verify_mode warnings -I -B -W error
cmp "$scratch/default.txt" "$scratch/optimized.txt"
cmp "$scratch/default.txt" "$scratch/warnings.txt"
mkdir -p receipts
for mode in default optimized warnings; do
    cp "$scratch/$mode.txt" "receipts/$mode.txt"
done
cat receipts/default.txt
printf 'R4 3/3 PASS | stdout and hall_slack.tsv byte-identical\n'
"$python_exe" -I -B --version
wc -c receipts/{default,optimized,warnings}.txt hall_slack.tsv
sha256sum receipts/{default,optimized,warnings}.txt hall_slack.tsv verify_exact.py
