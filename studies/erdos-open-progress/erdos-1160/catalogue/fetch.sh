#!/usr/bin/env bash
# Download the two public group-count tables read by the oracles and check
# their SHA-256 digests. The files are not redistributed here.
set -euo pipefail
cd -- "$(dirname -- "$0")"
get() {
  if [ ! -f "$1" ]; then
    curl -sSfL --retry 3 -o "$1.part" "$2"
    mv -- "$1.part" "$1"
  fi
}
get A000001.txt https://oeis.org/A000001/b000001.txt
get horn.json https://groups.quendi.de/gap/grps.json
sha256sum -c sources.sha256
