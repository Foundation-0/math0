#!/usr/bin/env bash
# Replays both certificate checkers over both halves in three isolated
# Python modes and requires byte-identical stdout and empty stderr.
# Full run: about 20 CPU-minutes per checker (3.5 min wall with the 12
# jobs run in parallel on 16 threads).
set -euo pipefail
cd -- "$(dirname -- "$0")"
export PYTHONDONTWRITEBYTECODE=1
PY=${PYTHON:-python3}
mkdir -p validation
runpart(){
    local name=$1 part=$2 first=$3 last=$4
    local tag out err
    local -a mode
    for tag in base opt warnings; do
        mode=()
        case "$tag" in
            opt) mode=(-O) ;;
            warnings) mode=(-W error) ;;
        esac
        out="validation/$name$part.$tag"
        err=$(mktemp)
        timeout -k 5 900 "$PY" -I -B "${mode[@]}" "checks/$name.py" "proof$part.txt" "$first" "$last" >"$out" 2>"$err"
        if [[ -s "$err" ]]; then cat "$err" >&2; rm -f "$err"; exit 1; fi
        rm -f "$err"
    done
    for tag in opt warnings; do cmp "validation/$name$part.base" "validation/$name$part.$tag"; done
    cat "validation/$name$part.base"
}
if [[ $# -gt 0 ]]; then runpart "$@"; exit; fi
for name in a b; do
    runpart "$name" 1 1 500000
    runpart "$name" 2 500001 1000000
done
timeout -k 5 60 "$PY" -I -B audit.py > validation/parity.txt
cat validation/parity.txt
