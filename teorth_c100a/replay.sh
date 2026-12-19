#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
root=https://raw.githubusercontent.com/theslyprofessor/planar-triangle-free-c100a/1b563af360e710635cf1f474f2b5e21d6bea6426
for name in cert_c100a.json.gz verify_c100a.py; do
    curl -fsSL --retry 3 "$root/$name" -o "$work/$name"
done
(cd "$work" && sha256sum -c <<'SUMS'
22feb692fdc24b2d9e5570b1d24b934939b0a669f8c38c72fd7198dcf031e695  cert_c100a.json.gz
726bc53172559e871c08a4643332f4d09f04f443da33291629a1dbe5d64f867e  verify_c100a.py
SUMS
)
python3 -I -B build.py "$work/cert_c100a.json.gz" "$work/result.json.gz"
python3 -I -B -W error "$work/verify_c100a.py" "$work/result.json.gz"
if [[ ${1:-} == --both ]]; then
    python3 -I -B basis.py "$work/cert_c100a.json.gz"
    python3 -I -B orbits.py "$work/cert_c100a.json.gz"
    python3 -I -B second.py "$work/result.json.gz"
    python3 -I -B mutations.py "$work/result.json.gz"
fi
