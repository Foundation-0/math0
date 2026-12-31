#!/bin/sh
# Run from the project root. A per-weight seed makes partitioning immaterial.
set -eu
mkdir -p .work
export TMPDIR="$PWD/.work"
g++ -std=c++17 -O3 -march=native weighing/split.cpp -o .work/split
g++ -std=c++17 -O3 -march=native weighing/hinge.cpp -o .work/walk
.work/walk 23 100 60000 1 97 > .work/walk.out 2> .work/walk.log
jobs=""
for m in 23 27 29 31; do
    if [ "$m" = 23 ]; then
        wl="93 99 107 109 113 115 117 119 129 131 133 135 137 139 141 145 147 149 151 153 155 157 161 163 165 167 169 171 173 175 177 179 181"
    else
        wl=$(seq $((4*m+1+(m==31)*2)) 2 $((8*m-3)))
    fi
    .work/split "$m" 25 80000000 23 $wl > ".work/all$m" 2> ".work/run$m" &
    jobs="$jobs $!"
done
for id in $jobs; do wait "$id"; done
cat .work/walk.out .work/all23 .work/all27 .work/all29 .work/all31 | sort -k1n -k2n > .work/catalog.txt
cat .work/run23 .work/run27 .work/run29 .work/run31 > .work/join.log
awk '$5!=1{print "miss",$1,$2; bad=1} END{if(NR!=203||bad)exit 1}' .work/join.log
# The reference search logs are not included in this archive.
if [ -f weighing/join.log ]; then cmp weighing/join.log .work/join.log; fi
if [ -f weighing/walk.log ]; then cmp weighing/walk.log .work/walk.log; fi
