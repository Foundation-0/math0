#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
timeout -k 5 15 lean --version
timeout -k 5 150 lake build
echo "lake build RC=0"
timeout -k 5 240 lake env leanchecker --fresh -v Obstruction647
echo "leanchecker --fresh -v Obstruction647 RC=0"
