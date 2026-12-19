#!/usr/bin/env bash
set -eu -o pipefail
cd "$(dirname "$0")"
if [[ ! -e build/factors.gz ]]; then bash generate.sh; fi
gzip -t build/factors.gz
g++ -std=c++17 -O3 -Wall -Wextra verify.cpp -lgmpxx -lgmp -o build/verify
gzip -dc build/factors.gz | ./build/verify > verify.log
python3 -I -B independent.py build/factors.gz > independent.log
python3 -I -O -B independent.py build/factors.gz > build/optimized
python3 -I -B -W error independent.py build/factors.gz > build/warnings
cmp independent.log build/optimized
cmp independent.log build/warnings
awk 'NR>1 {print $1, $2, $4, $5}' verify.log | sed 's/ *$//' | cmp - independent.log
sha256sum independent.log build/optimized build/warnings verify.log build/factors.gz
