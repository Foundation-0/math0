#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
work="$(mktemp -d)"
trap 'rm -rf -- "$work"' EXIT
for script in verify mutate; do
    for mode in isolated optimized warnings; do
        case "$mode" in
            isolated) options=(-I -B) ;;
            optimized) options=(-I -O -B) ;;
            warnings) options=(-I -B -W error) ;;
        esac
        out="$work/$script.$mode"
        if ! python3 "${options[@]}" "${script}_flag_algebras.py" >"$out" 2>"$out.err" || [[ -s "$out.err" ]]; then
            cat "$out.err" >&2
            exit 1
        fi
        cmp "$work/$script.isolated" "$out"
        printf '%s %s stderr=0 sha256=%s\n' "$script" "$mode" "$(sha256sum "$out" | cut -d' ' -f1)"
    done
done
cp "$work/verify.isolated" verification.txt
cp "$work/mutate.isolated" mutation_audit.txt
