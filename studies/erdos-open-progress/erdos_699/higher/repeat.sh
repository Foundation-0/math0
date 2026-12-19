#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p build
g++ -O3 -std=c++20 -Wall -Wextra below.cpp -lgmpxx -lgmp -o build/below
g++ -O3 -std=c++20 -Wall -Wextra tower.cpp -lgmpxx -lgmp -o build/tower
for pass in 1 2 3; do
  { build/below; build/tower 332193; } > "build/rows$pass.txt"
  cmp build/rows1.txt "build/rows$pass.txt"
done
sha256sum build/rows{1,2,3}.txt
cat build/rows1.txt
