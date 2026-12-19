#!/usr/bin/env bash
set -euo pipefail
case "${BASH_SOURCE[0]}" in
  */*) cd -- "${BASH_SOURCE[0]%/*}" ;;
esac
run_check() {
  local name=$1 limit=$2 rc=0
  shift 2
  {
    printf 'timeout -k 5 %s' "$limit"
    printf ' %s' "$@"
    printf '\n'
    timeout -k 5 "$limit" "$@" || rc=$?
    printf 'RC=%s\n' "$rc"
  } > "$name.log" 2>&1
  timeout -k 5 5 cat "$name.log"
  return "$rc"
}
run_check version 15 lean --version
run_check build 120 lake build
run_check axioms 60 lake env lean Audit.lean
run_check checker 480 lake env leanchecker --fresh -v Erdos850
