#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
trap 'rm -f .search.run .check.run' EXIT
g++ -O3 -march=native -fopenmp -Wall -Wextra -std=c++20 search.cpp -lgmpxx -lgmp -o .search.run
g++ -O3 -march=native -fopenmp -Wall -Wextra -std=c++20 check.cpp -lgmpxx -lgmp -o .check.run
./.check.run | diff -u checks.txt -
for i in {0..9}; do
    start=$((i*1000000000+1))
    if [ "$i" -eq 0 ]; then start=8; fi
    ./.search.run "$start" "$(((i+1)*1000000000))"
done | diff -u result.txt -
echo 'PASS'
