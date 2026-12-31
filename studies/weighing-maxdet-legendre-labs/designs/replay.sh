#!/bin/sh
# Re-run the two discovery searches and the finite BH core exclusions.
# Pass 'all' to include the larger exploratory searches (up to a few GB of RAM).
set -eu
cd "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
tmp=$(mktemp -d ./replay.XXXXXXXX)
cleanup() {
    for file in actual oct cores orbit prime pairs two; do
        if [ -f "$tmp/$file" ]; then unlink "$tmp/$file"; fi
    done
    rmdir "$tmp"
}
trap cleanup EXIT
compile() {
    g++ -std=c++20 -O3 -march=native -Wall -Wextra "$1.cpp" -o "$tmp/$1"
}
recheck() {
    name=$1
    shift
    "$@" > "$tmp/actual"
    cmp "$name.txt" "$tmp/actual"
}
compile oct
recheck oct "$tmp/oct" 55
recheck oct2 "$tmp/oct" 480 further
compile cores
recheck cores "$tmp/cores"
recheck pair10 python3 -I -B pair10.py
recheck frontier python3 -I -B frontier.py
if [ "${1:-}" = all ]; then
    for tool in orbit prime pairs two; do compile "$tool"; done
    recheck hits "$tmp/orbit"
    recheck dense "$tmp/orbit" dense
    recheck extra "$tmp/orbit" dense more
    recheck final "$tmp/orbit" dense more final
    for tool in prime pairs two; do recheck "$tool" "$tmp/$tool"; done
fi
echo 'PASS deterministic designs replay'
