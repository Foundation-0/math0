#!/usr/bin/env bash
# Use nauty 2.8.9's geng (normal graph6 ordering), GCC and Bash.
set -euo pipefail
cd "$(dirname "$0")"
bin=$(mktemp -d)
trap 'rm -f "$bin/census" "$bin/rows"; rmdir "$bin"' EXIT
geng=${GENG:-geng}
"${CXX:-g++}" -std=c++17 -Wall -Wextra -Werror -O3 census.cpp -o "$bin/census"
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
