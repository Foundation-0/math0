set -eo pipefail
generate() {
  head -n21 .work/base
  "${GAP:-gap}" -q -A -b -c "rng:=$1;;cap:=$2;;Read(\"search/small.g\");"
}
generate '[28..47]' 2000 | .work/sweep 1 0 2 5 > search/pairs5.txt &
generate '[172..212]' 2000 | .work/sweep 1 0 2 8 > search/pairs8.txt &
generate '[337..394]' 500 | .work/sweep 1 0 2 9 > search/pairs9.txt &
generate '[661..730]' 80 | .work/sweep 1 0 2 10 > search/pairs10.txt &
wait
