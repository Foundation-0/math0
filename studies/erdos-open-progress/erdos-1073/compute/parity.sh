#!/usr/bin/env bash
# Regenerate on [4,10^10), check both certificates on [4,10^12).
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS="${OMP_NUM_THREADS:-10}"
box="$(mktemp -d ./parity.XXXXXXXX)"
trap 'rm -rf -- "$box"' EXIT
exec > "$box/progress"
sed -n '/^[0-9]\{1,10\} /p' pairs_1e12.txt > "$box/prefix"
for mode in 1 2 3; do
    case "$mode" in
        1) flags=(-O2); py=(-I -B);;
        2) flags=(-O3 -march=native); py=(-I -B -O);;
        3) flags=(-O2 -march=native -fsanitize=undefined -fno-sanitize-recover)
           py=(-I -B -W error);;
    esac
    printf 'mode=%d compiler=(%s) Python=(%s)\n' "$mode" "${flags[*]}" "${py[*]}"
    flags+=(-Wall -Wextra -Werror -fopenmp)
    timeout -k 5 90 g++ -std=c++20 "${flags[@]}" prime.cpp -o "$box/p"
    timeout -k 5 90 gcc -std=c17 "${flags[@]}" reflected.c -o "$box/w"
    timeout -k 5 90 g++ -std=c++20 "${flags[@]}" direct.cpp -o "$box/d"
    timeout -k 5 480 "$box/p" 10000000000 > "$box/h"
    timeout -k 5 120 python3 "${py[@]}" combine.py 10000000000 "$box/h" > "$box/a"
    timeout -k 5 480 "$box/w" 10000000000 > "$box/b"
    cmp "$box/a" "$box/b"
    cmp "$box/a" "$box/prefix"
    echo "generated prefix agreement $(sha256sum < "$box/a")"
    timeout -k 5 120 python3 "${py[@]}" combine.py 1000000000000 prime_1e12.hits > "$box/full"
    cmp "$box/full" pairs_1e12.txt
    timeout -k 5 480 "$box/d" < pairs_1e12.txt > "$box/direct"
    cmp "$box/direct" "$box/full"
    echo "full direct check $(sha256sum < "$box/direct")"
    if [[ "$mode" == "1" ]]; then
        cp "$box/h" "$box/hits_base"
    else
        cmp "$box/hits_base" "$box/h"
    fi
    cp "$box/d" "$box/d$mode"
done
OMP_NUM_THREADS=1 timeout -k 5 240 python3 -IB boundaries.py "$box/p" "$box/w" > "$box/boundaries"
mv "$box/boundaries" boundaries.log
cmp pairs_1e12.txt reflected_1e12.txt
for mode in 1 2 3; do
    case "$mode" in
        1) py=(-I -B);;
        2) py=(-I -B -O);;
        3) py=(-I -B -W error);;
    esac
    OMP_NUM_THREADS=2 timeout -k 5 240 python3 "${py[@]}" audit.py pairs_1e12.txt reflected_1e12.txt prime_1e12.hits "$box/d$mode" > "$box/check$mode"
    cmp "$box/check1" "$box/check$mode"
    echo "mode $mode full dual audit $(sha256sum < "$box/check$mode")"
done
if find . -name __pycache__ -o -name '*.pyc' | grep -q .; then exit 1; fi
echo "R4_PARITY=3/3"
echo "PYCACHE=0"
mv "$box/check1" audit.log
mv "$box/progress" parity.log
