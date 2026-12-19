#!/usr/bin/env bash
# Download the eight Holt-Royle archives (Zenodo record 4010122, CC BY 4.0)
# into ./data. catalog.py verifies each against a pinned SHA-256.
set -euo pipefail
cd -- "$(dirname -- "$0")"
mkdir -p data
for n in 21 25 27 33 35 39 45 47; do
    f="data/alltrans$n.tar"
    [[ -s $f ]] && continue
    timeout -k 5 600 curl -fsSL --retry 3 -o "$f.part" \
        "https://zenodo.org/records/4010122/files/alltrans$n.tar?download=1"
    mv -- "$f.part" "$f"
done
echo "archives in catalogue/data"
