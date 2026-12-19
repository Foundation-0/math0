#!/usr/bin/env bash
# Regenerate big.rows (47 MB) and big.count (17 MB), which are omitted from
# the repository, and check them against the pinned digests. Needs GMP,
# OpenMP, a few GB of RAM and several minutes.
set -euo pipefail
cd "$(dirname "$0")"
work="$(mktemp -d "$PWD/.regen.XXXXXXXX")"
trap 'rm -rf "$work"' EXIT
g++ -O3 -std=c++20 -fopenmp -Wall -Wextra extend.cpp -lgmpxx -lgmp -o "$work/extend"
"$work/extend" 10000000 big 2>"$work/extend.log"
sha256sum --check OMITTED.sha256
