set -eo pipefail
export TMPDIR="$PWD/.work"
run() { python3 search/families.py base "$1" | .work/voltage "${@:2}" > search/b"$1"_"$5".txt; }
for i in 1 2; do
 (run PSL2_17 18 2 3 $i 500000 9
 run PSL2_31 3 0 1 $i 480000 9) &
 (run PGL2_17 9 1 3 $i 460000 9
 run PSL3_3 8 1 2 $i 380000 9) &
done
wait
