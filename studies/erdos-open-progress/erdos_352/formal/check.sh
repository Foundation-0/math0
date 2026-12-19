#!/usr/bin/env bash
# Fetch the pinned HumanFIA project, build it, and run both replays.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
commit=c037b16badc8e16c837b85910d387ff23b7449fc
root="$here/../upstream"
if [ -z "${HUMANFIA_DIR:-}" ] && [ ! -d "$root/.git" ]; then
  git clone --quiet https://github.com/humanfia/math "$root"
fi
if [ -z "${HUMANFIA_DIR:-}" ]; then
  git -C "$root" checkout --quiet "$commit"
  [ "$(git -C "$root" rev-parse HEAD)" = "$commit" ]
fi
export HUMANFIA_DIR="${HUMANFIA_DIR:-$root/erdos/erdos_352-lean4.35.0-rc3}"
cd "$HUMANFIA_DIR"
sha256sum --check --quiet "$here/../logs/upstream.sha256"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-6}"
lake exe cache get
lake build
"$here/replay.sh"
"$here/nanoda.sh"
grep -Fx 'Checked 61371 declarations with no errors' "$here/nanoda.log"
