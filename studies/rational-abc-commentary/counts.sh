#!/usr/bin/env bash
# Re-derive the math0-side counts quoted in CONVERGENCES.md.
# Usage: studies/rational-abc-commentary/counts.sh [REV]   (from anywhere in the repo)
# Each count is the number of files under lean/ matching the pattern, taken from the
# tracked files of REV (git grep on the commit, so untracked files never count).
# CONVERGENCES.md quotes the counts on main at acdce3e, which is the default REV, so
# the script prints the quoted numbers whatever is checked out. Pass another revision
# (for example HEAD) to see how the counts have moved since.
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
pin=acdce3e
rev="${1:-$pin}"
if ! git cat-file -e "$rev^{commit}" 2>/dev/null; then
  echo "error: $rev is not available in this clone (try: git fetch origin $rev)" >&2
  exit 1
fi
full="$(git rev-parse "$rev^{commit}")"
echo "counted at: ${full:0:7}"
if [ "$full" != "$(git rev-parse "$pin^{commit}" 2>/dev/null || true)" ]; then
  echo "note: CONVERGENCES.md quotes these counts at $pin; other revisions will differ"
fi
count() { printf '%-28s %s\n' "$1" "$(git grep -lE -e "$2" "$full" -- lean/ | wc -l)"; }
count 'WittVector' 'WittVector'
count 'binEntropy|negMulLog' 'binEntropy|negMulLog'
count "∑'|Summable" "∑'|Summable"
count 'primeCount' 'primeCount'
count 'ℚ_[' 'ℚ_\['
count 'padic' 'padic'
count 'vonMangoldt' 'vonMangoldt'
count 'factorization' 'factorization'
count 'vonMangoldt|factorization' 'vonMangoldt|factorization'
count 'decide +kernel' 'decide \+kernel'
