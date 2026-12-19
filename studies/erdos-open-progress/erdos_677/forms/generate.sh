#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
g++ -O3 -std=c++20 -Wall -Wextra forms.cpp -lgmpxx -lgmp -o forms
mkdir -p cert
ulimit -c 0
xargs -a bounds -n2 -P"${JOBS:-4}" bash -ec './forms "$1" "$2" "cert/$1.hex" > "cert/$1.log" 2>"cert/$1.progress" && rm "cert/$1.progress"' _
