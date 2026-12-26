#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
./run_checks.sh
mkdir -p .build/{single/Solution,spec/ChallengeDeps,ref,proof}
if ! test -s .build/nanoda_bin; then
  curl --fail --location --retry 3 https://github.com/josusanmartin/riemann/releases/download/nanoda-worker-0.4.32-1/nanoda_bin-linux-x86_64 -o .build/nanoda_bin
fi
sha256sum -c <<'SUMS'
0b0a1335b7bba0a6d3ad66cf2b7cd7861a1a4c985553dccfff0e3c983963f762  .build/nanoda_bin
434deba54f7ff46f8dfbc6d0aa676ec3d2b7391c5ef112fc8624e2a66a09c309  live/install-runtime.sh
0d751f367f07bc13e85814ccdc44392e4fa38874069e36a9416c50390c8b3dd6  live/check-export.sh
d19b997e43dc747eadc5c965fb7f3fa2d5bed30b9071109282a0dc3c42f1188d  live/nanoda.py
d56d8f00f0828a348690fde0607bee558ff5f8a4160d4c888e62da5e83d13bad  live/nanoda-release.json
SUMS
chmod +x .build/nanoda_bin
if ! test -d .build/runtime; then
  tmp=$(mktemp -d "$PWD/.build/install.XXXXXXXX")
  TMPDIR="$tmp" bash live/install-runtime.sh "$tmp/runtime" "$PWD/sources/compact-runtime.json"
  mv "$tmp/runtime" .build/runtime
  rmdir "$tmp"
fi
