#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
for mode in normal optimized werror; do
    case "$mode" in
        normal) opts=() ;;
        optimized) opts=(-O) ;;
        werror) opts=(-W error) ;;
    esac
    for oracle in lanes bits; do
        timeout -k 5 600 python3 -I -B "${opts[@]}" "oracle_$oracle.py" > "$oracle.$mode.log" 2> "$oracle.$mode.err"
    done
    for verifier in orders lucas; do
        timeout -k 5 40 python3 -I -B "${opts[@]}" "verify_$verifier.py" > "$verifier.$mode.log"
    done
done
find . -maxdepth 1 -name "*.err" -empty -delete
timeout -k 5 15 python3 -IB audit.py
