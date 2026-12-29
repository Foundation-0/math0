#!/usr/bin/env bash
# Run sequentially by default. Each lane has a separate 768 MiB address-space cap.
set -eu
cd "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
verify() {
  local mode=$1
  shift
  (ulimit -v 786432
   python3 "$@" verify.py >"$tmp/$mode.tsv" 2>"$tmp/$mode.err") || {
    cat "$tmp/$mode.err" >&2
    return 1
  }
}
if [[ "${R4_PARALLEL:-0}" == 1 ]]; then
  verify isolated -I -B & p1=$!
  verify optimized -I -O -B & p2=$!
  verify strict -I -B -W error & p3=$!
  status=0
  for pid in "$p1" "$p2" "$p3"; do wait "$pid" || status=1; done
  ((status==0)) || exit 1
else
  verify isolated -I -B
  verify optimized -I -O -B
  verify strict -I -B -W error
fi
for mode in optimized strict; do
  cmp "$tmp/isolated.tsv" "$tmp/$mode.tsv"
  cmp "$tmp/isolated.err" "$tmp/$mode.err"
done
if [[ -f metrics.tsv ]]; then cmp metrics.tsv "$tmp/isolated.tsv"; fi
cp "$tmp/isolated.tsv" metrics.tsv
mkdir -p receipts
{
  cat "$tmp/isolated.err"
  for mode in isolated optimized strict; do
    printf '%s stdout %s stderr %s\n' "$mode" "$(sha256sum <"$tmp/$mode.tsv" | cut -d' ' -f1)" "$(sha256sum <"$tmp/$mode.err" | cut -d' ' -f1)"
  done
  echo 'R4 3/3 PASS, byte-identical stdout and stderr'
} | tee receipts/R4.txt
