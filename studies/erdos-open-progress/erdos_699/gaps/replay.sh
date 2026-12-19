#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
replay_binary="$(mktemp ./replay.XXXXXXXX)"
trap 'rm -- "$replay_binary"' EXIT
run_set() {
    for mode in "$@"; do
        "$replay_binary" "$mode" | cmp - "$mode.log"
    done
}
for build in "$@"; do
    case "$build" in
        normal) options=(-O3);;
        warning) options=(-O2 -Wall -Wextra -Werror);;
        native) options=(-O3 -march=native);;
        *) echo "Unknown build $build" >&2; exit 2;;
    esac
    g++ -std=c++20 "${options[@]}" search.cpp -o "$replay_binary"
    run_set initial block1 &
    p1=$!
    run_set block2 far &
    p2=$!
    run_set block3 crt wide &
    p3=$!
    wait "$p1"
    wait "$p2"
    wait "$p3"
    echo "C++ $build reproduced all seven logs"
done
for program in large independently; do
    python3 -I -B "$program.py" | cmp - "$program.log"
    python3 -I -O -B "$program.py" | cmp - "$program.log"
    python3 -I -B -W error "$program.py" | cmp - "$program.log"
    python3 -I -OO -B "$program.py" | cmp - "$program.log"
    echo "Python $program.py matched $program.log under all four options"
done
