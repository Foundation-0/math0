#!/usr/bin/env bash
# Regenerate both JSON receipts in three interpreter flag modes and confirm
# the outputs are byte-identical, then rebuild the Lean library.
set -euo pipefail
cd "$(dirname "$0")"

PY="${PYTHON:-python3}"

run_modes() {
  # run_modes <script> <receipt>: run the script under -I -B, -I -O -B and
  # -I -B -W error, require byte-identical stdout and exit 0 each time,
  # and keep the first output as the receipt.
  local script="$1" receipt="$2"
  local first=""
  local flags
  for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
    local tmp
    tmp="$(mktemp)"
    # intentional word splitting of $flags
    $PY $flags "$script" data/seeds > "$tmp"
    if [ -z "$first" ]; then
      first="$tmp"
    else
      if ! cmp -s "$first" "$tmp"; then
        echo "MODE MISMATCH: $script under flags: $flags" >&2
        rm -f "$first" "$tmp"
        exit 1
      fi
      rm -f "$tmp"
    fi
  done
  cp "$first" "$receipt"
  rm -f "$first"
  echo "wrote $receipt (byte-identical across all three flag modes)"
}

run_modes src/solver.py results/solver_receipt.json
run_modes src/verify_independent.py results/verifier_receipt.json

if command -v lake >/dev/null 2>&1; then
  (cd lean && lake build --wfail)
  echo "lean build clean"
else
  echo "lake not found on PATH; skipping the Lean build" >&2
fi
