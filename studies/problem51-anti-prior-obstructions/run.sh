#!/usr/bin/env bash
# All builds and solver invocations are sequential.
set -euo pipefail
cd "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
mode=${1:-quick}
case "$mode" in
  quick|full) ;;
  *) echo 'usage: bash run.sh [quick|full]' >&2; exit 2 ;;
esac
sha256sum -c SHA256SUMS
scratch=$(mktemp -d "$PWD/.check.XXXXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
export TMPDIR="$scratch"
flags=(-O3 -std=c++20 -Wall -Wextra -Werror)
if grep -q -w popcnt /proc/cpuinfo 2>/dev/null; then flags+=(-mpopcnt); fi
for unit in verify four box repair orbits layers; do
  g++ "${flags[@]}" "$unit.cpp" -o "$scratch/$unit"
done
g++ "${flags[@]}" -DFIXED_BOX layers.cpp -o "$scratch/fixed"
check_log(){
  local name=$1
  shift
  echo "Checking $name"
  "$@" > "$scratch/$name.log"
  diff -u "logs/$name.log" "$scratch/$name.log"
}
for opt in normal O OO; do
  py=(python3 -I -B)
  if [[ $opt != normal ]]; then py+=("-$opt"); fi
  "${py[@]}" audit.py "$scratch" > "$scratch/audit-$opt.log"
  "${py[@]}" audit.py >> "$scratch/audit-$opt.log"
  diff -u logs/audit.log "$scratch/audit-$opt.log"
done
cat logs/audit.log
head -n 32 control34.txt > "$scratch/negative.txt"
: > "$scratch/verifiers.log"
for data in control34.txt near12.txt "$scratch"/hit*.txt "$scratch/negative.txt"; do
  expected=0
  if [[ $data == "$scratch/negative.txt" || $data == near12.txt ]]; then expected=1; fi
  status=0
  "$scratch/verify" "$data" > "$scratch/cpp.log" || status=$?
  [[ $status == "$expected" ]]
  for opt in normal O OO; do
    py=(python3 -I -B)
    if [[ $opt != normal ]]; then py+=("-$opt"); fi
    status=0
    "${py[@]}" verify.py "$data" > "$scratch/python.log" || status=$?
    [[ $status == "$expected" ]]
    diff -u "$scratch/cpp.log" "$scratch/python.log"
  done
  printf '%s ' "$(basename "$data")" >> "$scratch/verifiers.log"
  cat "$scratch/cpp.log" >> "$scratch/verifiers.log"
done
diff -u logs/verifiers.log "$scratch/verifiers.log"
cat "$scratch/verifiers.log"
check_log cross_box "$scratch/box" 4 4 3
check_log cross_four "$scratch/four" 4 4 3
check_log gap "$scratch/four" 4 4 4
check_log orbits "$scratch/orbits"
check_log repair "$scratch/repair" control34.txt
check_log wide "$scratch/layers" 4 3 2 4 34
if [[ $mode == full ]]; then
  check_log fixed "$scratch/fixed"
  for shape in 5x4 6x3; do
    for h in 2 3 4 5; do
      check_log "layers_${shape}_$h" "$scratch/layers" "${shape%x*}" "${shape#*x}" "$h" 2 34
    done
  done
  for g in 2 3 4; do check_log "cube_$g" "$scratch/box" 5 5 "$g"; done
fi
echo "$mode replay passed"
