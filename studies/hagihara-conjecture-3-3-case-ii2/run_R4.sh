#!/usr/bin/env bash
# R4 parity: 3 scripts x 3 modes; exit code, stderr bytes, stdout sha256 per run -> R4.json
set -u
cd "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C
PY=${PY:-python3}
MODES=("-I -B" "-I -O -B" "-I -B -W error")
SCRIPTS=(verify_wave2_exact.py independent_recheck.py mutate_wave2_exact.py)
TMP=$(mktemp -d)
{
echo "{"
echo "  \"python\": \"$($PY -c 'import sys;print(sys.version.split()[0])')\","
echo "  \"env\": \"CUDA_VISIBLE_DEVICES='' PYTHONDONTWRITEBYTECODE=1 LC_ALL=C\","
echo "  \"runs\": ["
first=1
allok=1
for s in "${SCRIPTS[@]}"; do
  ref=""
  for m in "${MODES[@]}"; do
    $PY $m "$s" >"$TMP/out" 2>"$TMP/err"; rc=$?
    eb=$(wc -c <"$TMP/err" | tr -d ' ')
    h=$(sha256sum "$TMP/out" | cut -d' ' -f1)
    last=$(tail -n 1 "$TMP/out" | sed 's/"/\\"/g')
    [ -z "$ref" ] && ref=$h
    same=true; [ "$h" != "$ref" ] && same=false
    { [ $rc -ne 0 ] || [ "$eb" -ne 0 ] || [ "$same" != true ]; } && allok=0
    [ $first -eq 0 ] && echo ","
    first=0
    printf '    {"script": "%s", "mode": "%s", "rc": %d, "stderr_bytes": %d, "stdout_sha256": "%s", "identical_to_first_mode": %s, "last_line": "%s"}' \
      "$s" "$m" "$rc" "$eb" "$h" "$same" "$last"
  done
done
echo ""
echo "  ],"
if [ $allok -eq 1 ]; then echo "  \"all_rc0_no_stderr_identical\": true"; else echo "  \"all_rc0_no_stderr_identical\": false"; fi
echo "}"
} > R4.json
rm -rf "$TMP"
cat R4.json
[ $allok -eq 1 ]
