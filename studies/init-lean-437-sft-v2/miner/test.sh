#!/usr/bin/env bash
set -euo pipefail
logs=$(mktemp -d "${LEAN_SFT_WORK:-${TMPDIR:-/tmp}}/r4.XXXXXXXX")
trap 'rm -f "$logs"/mode-*.log; rmdir "$logs"' EXIT

run_mode() {
  echo "python3 $*"
  python3 "$@" tests/test_corpus.py
  python3 "$@" miner/build_init_lean_sft.py check | sha256sum
  echo 'RC=0'
}

# These passes only read the same immutable inputs. Collect logs in mode order.
pids=()
run_mode -I -B > "$logs/mode-1.log" 2>&1 &
pids+=("$!")
run_mode -I -O -B > "$logs/mode-2.log" 2>&1 &
pids+=("$!")
run_mode -I -B -W error > "$logs/mode-3.log" 2>&1 &
pids+=("$!")
rc=0
for pid in "${pids[@]}"; do
  wait "$pid" || rc=1
done
cat "$logs"/mode-*.log > receipts/R4.log
exit "$rc"
