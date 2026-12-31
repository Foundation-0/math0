set -eo pipefail
export TMPDIR="$PWD/.work"
g++ -O3 -march=native -std=c++17 search/voltage.cpp -o .work/voltage
run() { python3 search/families.py base "$1" | .work/voltage "${@:2}" > search/v"$1"_"$5".txt; }
for i in 1 2 3 4; do
 (run A7 17 1 4 $i 190000 9
 run PSL2_19 13 1 5 $i 290000 9) &
done
wait
