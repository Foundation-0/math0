#!/usr/bin/env bash
# The quick checks are self-contained. The graph streams use nauty 2.8.9.
set -euo pipefail
cd "$(dirname "$0")"
bin=$(mktemp -d)
cleanup() {
    rm -f "$bin"/{census,attachments,boundary,branches,transfer,rows,expected}
    rmdir "$bin"
}
trap cleanup EXIT
geng=${GENG:-geng}
compile() {
    "${CXX:-g++}" -std=c++17 -Wall -Wextra -Werror -O3 -march=native "$1.cpp" -o "$bin/$1"
}
quick() {
    python3 -I -B -W error regular.py
    python3 -I -B -W error independent_regular.py
    python3 -I -B -W error bridge.py
    python3 -I -B -W error check_counts.py
    compile transfer
    printf '%s\n' 'E~~w' 'JCdcrIYXVo?' 'JCdbMMw]Dp?' 'JCdbJNWmDp?' 'JQhTV`[jal?' |
        "$bin/transfer" --direct |
        grep -Fx 'graphs=5 oriented_cuts=232 direct=232 K6_exceptions=30 interior=12 types=5 failures=0'
}
census() {
    compile census
    {
        for n in {1..10}; do "$geng" -cq "$n" | "$bin/census"; done
        "$geng" -cq 11 10:22 | "$bin/census"
        "$geng" -cqd4D6 11 | "$bin/census"
        "$geng" -cqd4D5 12 | "$bin/census"
        "$geng" -cqd5D5 12 | "$bin/census"
        "$geng" -cqd5D6 12 | "$bin/census"
        "$geng" -cqd5D5 14 | "$bin/census"
    } | tee "$bin/rows"
    diff -u census.tsv "$bin/rows"
}
components() {
    compile attachments
    {
        for h in {1..6}; do "$geng" -cq "$h" | "$bin/attachments" --audit; done
        for ((h = 7; h <= $1; ++h)); do "$geng" -cq "$h" | "$bin/attachments"; done
    } | tee "$bin/rows"
    head -n "$1" attachments.txt > "$bin/expected"
    diff -u "$bin/expected" "$bin/rows"
}
boundary() {
    compile boundary
    {
        "$geng" -cqd1 10 17:23 | "$bin/boundary"
        "$geng" -cqd2 11 20:24 | "$bin/boundary"
        "$geng" -cqd3 12 23:25 | "$bin/boundary"
    } | tee "$bin/rows"
    diff -u boundary.txt "$bin/rows"
}
bridges() {
    compile branches
    for n in {1..10}; do "$geng" -cq "$n"; done |
        "$bin/branches" | python3 -I -B -W error bridge.py --blocks
}
rings() {
    compile transfer
    {
        for n in {5..9}; do "$geng" -cqd4D6 "$n" | "$bin/transfer" --direct; done
        for n in 10 11; do "$geng" -cqd4D6 "$n" | "$bin/transfer"; done
        for n in 12 14; do "$geng" -cqd5D5 "$n" | "$bin/transfer"; done
    } | tee "$bin/rows"
    diff -u transfer.txt "$bin/rows"
}
case "${1:-census}" in
    quick) quick ;;
    census) census ;;
    boundary) components 9; boundary ;;
    components) components 10 ;;
    bridges) bridges ;;
    rings) rings ;;
    all) quick; census; components 10; boundary; bridges; rings ;;
    *) echo 'usage: bash replay.sh [quick|census|boundary|components|bridges|rings|all]' >&2; exit 2 ;;
esac
