#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export CUDA_VISIBLE_DEVICES="" TMPDIR="$PWD" PYTHONDONTWRITEBYTECODE=1
mkdir -p receipts
for script in "${@:-verify_laver_limit.py}"; do
    name=${script%.py}
    python3 -I -B "$script" > "receipts/$name.IB.txt"
    python3 -I -O -B "$script" > "receipts/$name.IOB.txt"
    python3 -I -B -W error "$script" > "receipts/$name.IBWerror.txt"
    cmp "receipts/$name.IB.txt" "receipts/$name.IOB.txt"
    cmp "receipts/$name.IB.txt" "receipts/$name.IBWerror.txt"
    sha256sum "receipts/$name."I*.txt
    printf 'PASS %s 3/3\n' "$script"
done
