set -eo pipefail
export TMPDIR="$PWD/.work"
g++ -O3 -march=native -Wall -Wextra -std=c++17 search/sweep.cpp -o .work/sweep
run() { python3 search/families.py "$1" "${@:6}" | .work/sweep "$2" 0 "$3" "$4" > search/"$5".txt; }
run extra 90000 3 10 deep3 PSL2_16xC3 PSL2_17xC5 A7xC5 PGL2_13xC6 &
run extra 12000 4 9 deep4 PSL2_23xC7 A7xC17 PSL2_31xC3 PSL2_17xC18 &
run base 120000 3 10 gl GL2_11 &
python3 search/families.py base | .work/sweep 6000 >search/base.txt &
python3 search/families.py extra | .work/sweep 6000 >search/extra.txt &
wait
