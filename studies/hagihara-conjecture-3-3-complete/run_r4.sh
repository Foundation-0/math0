#!/usr/bin/env bash
# run_r4.sh -- 3x R4 parity: every script under (-I -B), (-I -O -B), (-I -B -W error).
# Requires: exit 0, empty stderr, byte-identical stdout across the three modes, per script.
# Writes R4.json and R4_logs/<script>.<mode>.{out,err}.  Exit 0 iff 9/9 runs pass with parity.
set -u
cd "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C PYTHONHASHSEED=0
PY="${PYTHON:-python3}"
SCRIPTS=(verify_conj33_complete.py independent_recheck.py mutation_test.py)
MODES=("-I -B" "-I -O -B" "-I -B -W error")
TAGS=(IB IOB IBWerror)
mkdir -p R4_logs
ok=0; total=0; parity_ok=1
json='{"python": "'"$($PY -I -c 'import sys; print(sys.version.split()[0])')"'", "runs": ['
first=1
for s in "${SCRIPTS[@]}"; do
  ref=""
  for i in 0 1 2; do
    out="R4_logs/${s%.py}.${TAGS[$i]}.out"; err="R4_logs/${s%.py}.${TAGS[$i]}.err"
    # shellcheck disable=SC2086
    $PY ${MODES[$i]} "$s" >"$out" 2>"$err"; rc=$?
    sha=$(sha256sum "$out" | cut -d' ' -f1); errb=$(stat -c %s "$err")
    total=$((total+1))
    if [ "$rc" -eq 0 ] && [ "$errb" -eq 0 ]; then ok=$((ok+1)); fi
    if [ -z "$ref" ]; then ref="$sha"; elif [ "$sha" != "$ref" ]; then parity_ok=0; fi
    printf '%-28s %-16s exit=%d stderr_bytes=%d stdout_sha256=%s\n' "$s" "${MODES[$i]}" "$rc" "$errb" "$sha"
    [ $first -eq 1 ] || json+=', '
    first=0
    json+='{"script": "'"$s"'", "mode": "'"${MODES[$i]}"'", "exit": '"$rc"', "stderr_bytes": '"$errb"', "stdout_sha256": "'"$sha"'"}'
  done
done
json+='], "passed": '"$ok"', "total": '"$total"', "stdout_parity": '"$([ $parity_ok -eq 1 ] && echo true || echo false)"'}'
printf '%s\n' "$json" | $PY -I -c 'import json,sys; print(json.dumps(json.loads(sys.stdin.read()), indent=1, sort_keys=True))' > R4.json
echo "R4: $ok/$total runs exit 0 with empty stderr; stdout parity per script: $([ $parity_ok -eq 1 ] && echo YES || echo NO)"
[ "$ok" -eq "$total" ] && [ $parity_ok -eq 1 ]
