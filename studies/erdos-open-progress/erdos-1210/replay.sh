#!/usr/bin/env bash
# Replay every finite check for Erdős #1210; add --lean for the Lean build.
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
timeout -k 5 900 bash verify/replay.sh | tee verify/replay.log
timeout -k 5 570 bash verify/periods.sh | tee verify/periods.log
timeout -k 5 210 bash verify/generator.sh | tee verify/generator.log
sha256sum -c OMITTED.sha256
if find . -name __pycache__ -o -name '*.pyc' | grep -q .; then echo 'bytecode cache found'; exit 1; fi
if [[ "${1:-}" == --lean ]]; then
  timeout -k 5 3600 bash lean/replay.sh
fi
echo 'PASS all finite checks'
