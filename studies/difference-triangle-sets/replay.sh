#!/usr/bin/env bash
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2
set -euo pipefail
cd -- "$(dirname -- "$0")"
work=$(mktemp -d ./.reproduce.XXXXXXXX)
trap 'rm -rf -- "$work"' EXIT
mkdir "$work/generated"
g++ -O3 -march=native -std=c++17 -Wall -Wextra -Werror src/replay.cpp -o "$work/replay"
g++ -O3 -march=native -std=c++17 -Wall -Wextra -Werror src/check.cpp -o "$work/check"
while read -r n k params; do
    [[ $n =~ ^[0-9]+$ && $k =~ ^[0-9]+$ ]]
    file="n${n}k${k}.txt"
    test ! -e "$work/generated/$file"
    "$work/replay" <<< "$n $k $params" > "$work/generated/$file"
    cmp "data/$file" "$work/generated/$file"
    echo "Reproduced $file"
done < restarts.txt
"$work/check" "$work/generated"
"$work/check" data
for oracle in src/direct.py src/shifts.py; do
    python3 -I -B "$oracle" data
    python3 -I -O -B "$oracle" data
    python3 -I -B -W error "$oracle" data
done
python3 -I -B -W error src/bind.py
python3 -I -B -W error src/tamper.py "$work"
