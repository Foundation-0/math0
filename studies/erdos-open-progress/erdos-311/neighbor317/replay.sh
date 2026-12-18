#!/bin/bash
set -euo pipefail
case "${BASH_SOURCE[0]}" in
  */*) cd -- "${BASH_SOURCE[0]%/*}" ;;
esac
run_check() {
  local file=$1 seconds=$2 outcome=0
  shift 2
  {
    printf 'timeout -k 5 %s' "$seconds"
    printf ' %s' "$@"
    printf '\n'
    timeout -k 5 "$seconds" "$@" || outcome=$?
    printf 'RC=%s\n' "$outcome"
  } > "$file" 2>&1
  timeout -k 5 5 cat "$file"
  return "$outcome"
}
run_check build.log 180 lake build
run_check axioms.log 120 lake env lean Audit.lean
run_check checker.log 600 lake env leanchecker --fresh -v Frequent
