#!/usr/bin/env bash
# Replay the two independent structural enumerations in three builds.
set -euo pipefail
cd -- "$(dirname -- "$0")"
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
for mode in regular optimized checked; do
    case "$mode" in
        regular) flags=(-O2) ;;
        optimized) flags=(-O3 -DNDEBUG) ;;
        checked) flags=(-O2 -D_GLIBCXX_ASSERTIONS -Wall -Wextra -Wpedantic -Werror) ;;
    esac
    for id in a b; do
        timeout -k 5 300 g++ -std=c++20 "${flags[@]}" "oracle_$id.cpp" -o "$out/check"
        timeout -k 5 300 "$out/check" > "$out/$mode.$id"
    done
    cmp "$out/$mode.a" "$out/$mode.b"
    cmp "$out/regular.a" "$out/$mode.a"
    printf 'Critical graph check %s\n' "$mode"
    cat "$out/$mode.a"
done
