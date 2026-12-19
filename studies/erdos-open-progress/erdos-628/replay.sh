#!/usr/bin/env bash
# Fast replay: both circulant certificate readers and their negative controls
# in three Python modes, then the source audit. Options add the slower parts:
#   --critical   structural enumerations (g++, a few minutes)
#   --catalogue  vertex-transitive catalogue (g++, rustc, archives from catalogue/fetch.sh)
#   --lean       Lean 4.37.1 build and leanchecker --fresh
#   --all        everything
set -euo pipefail
cd -- "$(dirname -- "$0")"
export PYTHONDONTWRITEBYTECODE=1
critical=0 catalogue=0 lean=0
for arg in "$@"; do
    case $arg in
        --critical) critical=1 ;;
        --catalogue) catalogue=1 ;;
        --lean) lean=1 ;;
        --all) critical=1 catalogue=1 lean=1 ;;
        *) echo "unknown option $arg" >&2; exit 2 ;;
    esac
done
for mode in normal optimized warnings; do
    flags=(-I -B)
    case $mode in
        optimized) flags+=(-O) ;;
        warnings) flags+=(-W error) ;;
    esac
    a=$(timeout -k 5 300 python3 "${flags[@]}" circulant/oracle_a.py)
    b=$(timeout -k 5 300 python3 "${flags[@]}" circulant/oracle_b.py)
    c=$(timeout -k 5 60 python3 "${flags[@]}" circulant/controls.py)
    if [[ $a != "$b" ]]; then
        printf 'oracle disagreement in %s mode\n' "$mode" >&2
        exit 1
    fi
    if [[ $mode == normal ]]; then
        base_a=$a base_c=$c
        printf '%s\n%s\n' "$a" "$c"
    elif [[ $a != "$base_a" || $c != "$base_c" ]]; then
        printf 'output differs in %s mode\n' "$mode" >&2
        exit 1
    fi
    printf 'circulant PASS %s\n' "$mode"
done
timeout -k 5 30 python3 -I -B audit.py
if [[ -n $(find . -name __pycache__ -o -name '*.py[co]') ]]; then
    echo 'bytecode artifact' >&2
    exit 1
fi
(( critical )) && timeout -k 5 1800 bash critical/check.sh
(( catalogue )) && timeout -k 5 3600 bash catalogue/check.sh
(( lean )) && timeout -k 5 600 bash lean/check.sh
echo 'replay PASS'
