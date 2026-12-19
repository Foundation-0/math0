#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export PYTHONDONTWRITEBYTECODE=1
check_lean_stage() {
  local log=$1 seconds=$2 status=0
  shift 2
  {
    printf '%s' "timeout -k 5 $seconds"
    printf ' %q' "$@"
    printf '\n'
    timeout -k 5 "$seconds" "$@" || status=$?
    printf 'RC=%d\n' "$status"
  } > "$log" 2>&1
  cat "$log"
  return "$status"
}
check_lean_stage build.log 480 lake build
check_lean_stage axioms.log 120 lake env lean Audit.lean
check_lean_stage checker.log 1200 lake env leanchecker --fresh -v Powers1142
