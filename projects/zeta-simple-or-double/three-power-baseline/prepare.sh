#!/usr/bin/env bash
# Recreate the public source, optionally installing the official compact worker.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .build
base=https://raw.githubusercontent.com/josusanmartin/riemann
rev=060074a2ee10f9dfb315ebae05a6f9e5f8233fbc
fetch() {
    local url=$1 path=$2 digest=$3
    if ! test -f "$path"; then
        curl -fsSL --retry 3 "$url" -o "$path.tmp"
        echo "$digest  $path.tmp" | sha256sum -c -
        mv "$path.tmp" "$path"
    fi
    echo "$digest  $path" | sha256sum -c -
}
fetch "$base/c3d190257c51cb16e7b659b94cea0a9706a1e967/submissions/ajp88-rh-simple-or-double-second-order/proof/Solution.lean" \
    sources/Solution.lean 23a74989deb0cfd7d67ff62be4ba63847088fa3f60df8c2768abf08739d0c2ef
fetch "$base/$rev/challenge/templates/Low.Candidate.lean" \
    sources/Low.lean af0ac30312110c8f2e1d8963a3c44f8d3045f458e0edfc6b521a90c7d5f7f9c5
python3 -I -B unpack_record.py .build/decoded
sed -n '2888,2921p' .build/decoded/chunk9.txt | cmp sources/gram.txt -
python3 -I -B assemble.py > .build/assembled.lean
if test -e Solution.lean; then
    cmp Solution.lean .build/assembled.lean
else
    cp .build/assembled.lean Solution.lean
fi
sha256sum -c source.sha256
case ${1-} in
    '') exit 0 ;;
    runtime) ;;
    *) echo "Usage: ./prepare.sh [runtime]" >&2; exit 2 ;;
esac
fetch "$base/$rev/boat/compact/install-runtime.sh" \
    .build/install-runtime.sh 434deba54f7ff46f8dfbc6d0aa676ec3d2b7391c5ef112fc8624e2a66a09c309
fetch https://github.com/josusanmartin/riemann/releases/download/nanoda-worker-0.4.32-1/nanoda_bin-linux-x86_64 \
    .build/nanoda_bin 0b0a1335b7bba0a6d3ad66cf2b7cd7861a1a4c985553dccfff0e3c983963f762
chmod +x .build/nanoda_bin
fetch "$base/$rev/boat/compact/check-export.sh" .build/check-export.sh 0d751f367f07bc13e85814ccdc44392e4fa38874069e36a9416c50390c8b3dd6
fetch "$base/$rev/boat/compact/nanoda.py" .build/nanoda.py d19b997e43dc747eadc5c965fb7f3fa2d5bed30b9071109282a0dc3c42f1188d
fetch "$base/$rev/boat/compact/nanoda-release.json" .build/nanoda-release.json d56d8f00f0828a348690fde0607bee558ff5f8a4160d4c888e62da5e83d13bad
if ! test -d .build/runtime; then
    tmp=$(mktemp -d "$PWD/.build/install.XXXXXXXX")
    TMPDIR="$tmp" bash .build/install-runtime.sh "$tmp/runtime" "$PWD/../full-basis/sources/compact-runtime.json"
    mv "$tmp/runtime" .build/runtime
    rmdir "$tmp"
fi
