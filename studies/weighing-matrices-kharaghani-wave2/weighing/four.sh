#!/bin/sh
set -eu
mkdir -p .work
export TMPDIR="$PWD/.work"
g++ -std=c++17 -O3 -march=native weighing/four.cpp -o .work/four
jobs=""
echo 135 140 145 149 155 156 157 158 159 160 | .work/four 41 80 180000 > .work/gs41 2>.work/f41 &
jobs="$jobs $!"
echo 167 168 | .work/four 43 200 180000 >.work/gs43 2>.work/f43 &
jobs="$jobs $!"
echo 167 168 173 175 176 177 | .work/four 45 75 180000 > .work/gs45 2>.work/f45 &
jobs="$jobs $!"
seq 93 186 | grep -Ev '^(94|141)$' | .work/four 47 24 180000 > .work/gs47 2>.work/f47 &
jobs="$jobs $!"
for id in $jobs; do wait "$id"; done
echo 'n,w,profiles,swaps,minimum' >.work/four.csv
cat .work/f41 .work/f43 .work/f45 .work/f47 >>.work/four.csv
cmp weighing/four.csv .work/four.csv
