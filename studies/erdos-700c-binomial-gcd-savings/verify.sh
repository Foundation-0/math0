#!/usr/bin/env sh
# Usage: LEAN_PATH=<Mathlib build paths> sh verify.sh
# All build artifacts stay in a temporary directory outside the repository.
set -eu
cd "$(dirname "$0")"
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
cp BinomialGcd.lean lean-toolchain "$TMP"/
(
  cd "$TMP"
  lean -DwarningAsError=true -o BinomialGcd.olean BinomialGcd.lean
  LEAN_PATH="$TMP:$LEAN_PATH" "$HOME/.local/bin/leanchecker" -v BinomialGcd </dev/null
  LEAN_PATH="$TMP:$LEAN_PATH" "$HOME/.local/bin/leanchecker" --fresh BinomialGcd </dev/null
)
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 $flags verify_binomial_gcd.py | cmp - expected_output.txt
done
echo "all checks passed"
