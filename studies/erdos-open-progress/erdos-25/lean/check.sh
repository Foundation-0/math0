#!/usr/bin/env bash
# Build Sieve25 (core Lean only, no Mathlib) and replay it with leanchecker --fresh.
set -euo pipefail
cd -- "$(dirname -- "$0")"
trap 'rm -rf .lake' EXIT
{
  lean --version
  timeout -k 5 300 lake build 2>&1
  echo "lake build RC=0"
  timeout -k 5 300 lake env leanchecker --fresh Sieve25
  echo "leanchecker --fresh Sieve25 RC=0"
} | tee build.log
