set -eu
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2
temp=$(mktemp)
trap 'unlink "$temp"' EXIT
for program in oracle_a.py oracle_b.py; do
  for flags in '-I -B' '-I -O -B' '-I -B -W error'; do
    python3 $flags "$program" > "$temp"
    cmp counts.txt "$temp"
    echo "$program $flags passed"
  done
done
