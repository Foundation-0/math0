#!/usr/bin/env bash
set -euo pipefail
cd -- "$(timeout -k 5 5 dirname -- "${BASH_SOURCE[0]}")"
verify_step() {
  local file=$1 limit=$2 rc=0
  shift 2
  {
    printf 'timeout -k 5 %s' "$limit"
    printf ' %s' "$@"
    printf '\n'
    timeout -k 5 "$limit" "$@" || rc=$?
    printf 'RC=%s\n' "$rc"
  } >"$file" 2>&1
  timeout -k 5 5 cat "$file"
  return "$rc"
}
verify_step build.log 200 lake build
verify_step axioms.log 90 lake env lean Audit.lean
verify_step transfer_checker.log 840 lake env leanchecker --fresh -v Transfer
