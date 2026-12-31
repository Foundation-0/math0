#!/usr/bin/env bash
set -euo pipefail
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=4 PYTHONDONTWRITEBYTECODE=1 LC_ALL=C
cd "$(dirname "$0")"
inventory() {
    if find . \( -name .lake -o -name __pycache__ -o -name '*.pyc' -o -name '*.html' -o -type l \) -print -quit | grep -q .; then
        echo "Unexpected generated file or link" >&2
        return 1
    fi
    diff -u <(cut -c67- SHA256SUMS) <(find . -type f ! -path ./SHA256SUMS -printf '%P\n' | sort)
    sha256sum -c SHA256SUMS
}
inventory
./lean/check.sh
python3 -I -B -W error python/check.py
inventory
