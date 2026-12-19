#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p build
for opt in 1 2 3; do
    for f in farey convergents; do
        g++ -std=c++17 -Wall -Wextra -Werror "-O$opt" "$f.cpp" -lgmpxx -lgmp -o "build/$f-$opt"
    done
    ./build/convergents-"$opt" 1200 > "build/cf$opt.log"
    cmp "build/cf$opt.log" cf.log
    ./build/farey-"$opt" > "build/farey$opt.log"
    cmp "build/farey$opt.log" farey.log
done
sha256sum build/*.log
