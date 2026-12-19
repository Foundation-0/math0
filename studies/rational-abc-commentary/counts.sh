#!/usr/bin/env bash
# Re-derive the math0-side counts quoted in CONVERGENCES.md.
# Usage: studies/rational-abc-commentary/counts.sh   (from anywhere in the repo)
# Each count is the number of files under lean/ matching the pattern.
# CONVERGENCES.md quotes them on main at acdce3e.
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
echo "commit: $(git rev-parse --short HEAD)"
count() { printf '%-28s %s\n' "$1" "$(grep -rlE -- "$2" lean/ | wc -l)"; }
count 'WittVector'            'WittVector'
count 'binEntropy|negMulLog'  'binEntropy|negMulLog'
count "∑'|Summable"           "∑'|Summable"
count 'primeCount'            'primeCount'
count 'ℚ_['                   'ℚ_\['
count 'padic'                 'padic'
count 'vonMangoldt'           'vonMangoldt'
count 'factorization'         'factorization'
count 'vonMangoldt|factorization' 'vonMangoldt|factorization'
count 'decide +kernel'        'decide \+kernel'
