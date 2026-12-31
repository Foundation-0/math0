#!/bin/bash
# Run from deliverable/. Keep all transient files below this directory.
set -euo pipefail
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2 LEAN_NUM_THREADS=1
if [[ "${1-}" != in_scope ]]; then
  exec systemd-run --user --scope --quiet -p MemoryMax=345M -p MemoryHigh=315M \
    -p MemorySwapMax=0 bash "$0" in_scope
fi
tmp=$(mktemp -d "$PWD/.lean-run.XXXXXX")
trap 'python3 -c "import shutil,sys; shutil.rmtree(sys.argv[1])" "$tmp"' EXIT
export TMPDIR="$tmp"
cd lean
lean --version
lake --version
# Keep identical Init files chargeable to this private memory scope instead
# of depending on how much of the system cache another job has warmed up.
core=$(lean --print-prefix)/lib/lean
cp --reflink=never -r "$core"/Init{,.*} "$tmp/"
diff -qr "$core/Init" "$tmp/Init"
for f in "$core"/Init.*; do cmp "$f" "$tmp/${f##*/}"; done
echo "Init copies identical"
export LEAN_PATH="$PWD/.lake/build/lib/lean:$tmp"
measure() {
  python3 - "$@" <<'PY'
import sys, subprocess, resource, os
print("+", *(x.replace(os.path.expanduser("~"),"$HOME") for x in sys.argv[1:]), flush=True)
rc = subprocess.call(sys.argv[1:])
rss = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
print(f'RC={rc} peak_child_RSS_KiB={rss}', flush=True)
if rss >= 500 * 1024:
    raise SystemExit('resident set exceeded limit')
raise SystemExit(rc)
PY
}
measure lake build --wfail
# Lake puts its build directory before the system library. Expose only
# verified byte-identical Init data here to keep mapped pages reclaimable.
lib="$PWD/.lake/build/lib/lean"
for f in "$tmp"/Init{,.*}; do ln -sT "$f" "$lib/${f##*/}"; done
cleanup_links() {
  for f in "$tmp"/Init{,.*}; do
    target="$lib/${f##*/}"
    if [[ -L "$target" && $(readlink "$target") == "$f" ]]; then unlink "$target"; fi
  done
}
trap 'cleanup_links; python3 -c "import shutil,sys; shutil.rmtree(sys.argv[1])" "$tmp"' EXIT
measure lake env "$HOME/.local/bin/leanchecker" --fresh -v Astra
