set -eo pipefail
export TMPDIR="$PWD/.work"
run() { python3 search/families.py "$1" "${@:6}" | .work/sweep "$2" 0 "$3" "$4" > search/"$5".txt; }
run extra 1300000 3 10 larger3 A7xC5 PSL2_16xC3 PSL2_17xC5 &
run extra 300000 4 9 larger4 PSL2_23xC7 A7xC17 &
run base 500000 3 7 t37 S5xC10 A5xC20 PSL2_5xC20 AGL1_37 &
run base 1000000 4 6 t46 S6xC2 A6xC4 AGL1_41 PSL2_8xC3 GL2_5xC3 &
run base 400000 3 8 t38 A6xC6 S6xC3 AGL1_47 PSL2_13xC2 SL2_13 PGL2_13 &
wait
