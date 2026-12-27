#!/usr/bin/env bash
set -euo pipefail
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2 PYTHONDONTWRITEBYTECODE=1 LEAN_NUM_THREADS=1
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
export TMPDIR="$tmp"
sha256sum -c --quiet SHA256SUMS
compile() {
    g++ -std=c++17 -O3 -mpopcnt -Wall -Wextra -Werror "src/$1.cpp" -o "$tmp/$1"
}
repeat_result() {
    local file=$1 script=$2
    shift 2
    python3 -I -B -W error "src/$script.py" "$@" >"$tmp/$file"
    cmp "$tmp/$file" "results/$file"
    printf 'Reproduced %s\n' "$file"
}
replay() {
    compile certify
    repeat_result lifts.csv lifts
    repeat_result exact.txt construct "$tmp/certify"
    repeat_result comparison.csv compare
    repeat_result scores.csv scores
    repeat_result audit.csv audit
    python3 -I -B src/emit.py
    for mode in '-I -B' '-I -O -B' '-I -B -W error'; do
        read -ra opts <<< "$mode"
        python3 "${opts[@]}" src/tamper.py >"$tmp/tamper.txt"
        cmp "$tmp/tamper.txt" results/tamper.txt
    done
    cat results/tamper.txt
}
roots() {
    compile certify
    repeat_result roots.txt roots "$tmp/certify"
}
oracles() {
    for side in a b; do
        for mode in '-I -B' '-I -O -B' '-I -B -W error'; do
            read -ra opts <<< "$mode"
            echo "Starting $side $mode"
            python3 "${opts[@]}" "oracle_$side.py" >"$tmp/$side.jsonl"
            cmp "$tmp/$side.jsonl" "results/oracle_$side.jsonl"
            sha256sum "results/oracle_$side.jsonl"
        done
    done
}
search() {
    compile groups
    compile sample
    repeat_result discovery.csv search "$tmp/sample"
    "$tmp/groups" 120 >"$tmp/groups.txt"
    cmp "$tmp/groups.txt" results/groups.txt
    repeat_result drop.csv drop
}
case ${1:-all} in
    all) replay; roots; oracles; bash src/formal.sh; search ;;
    replay) replay ;;
    roots) roots ;;
    oracles) oracles ;;
    formal) bash src/formal.sh ;;
    search) search ;;
    *) echo 'Usage: bash verify.sh [replay|roots|oracles|formal|search]' >&2; exit 2 ;;
esac
