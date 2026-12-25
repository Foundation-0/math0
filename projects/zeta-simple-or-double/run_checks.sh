#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
py=${PYTHON:-python3}
mkdir -p receipts
"$py" -I -B - <<'PY'
from pathlib import Path
from ast import parse, walk, Assert
for p in sorted(Path('.').glob('verify_*.py')):
    count = sum(isinstance(n,Assert) for n in walk(parse(p.read_text())))
    print(p, 'Assert nodes =', count)
    if count:
        raise RuntimeError(p)
PY
for name in farkas_simple_or_double zeta_bareiss_inertia note_000201 marked_extension; do
  for mode in base opt warnings; do
    case $mode in
      base) flags=(-I -B) ;;
      opt) flags=(-I -O -B) ;;
      warnings) flags=(-I -B -W error) ;;
    esac
    log="receipts/$name.$mode.log"
    "$py" "${flags[@]}" "verify_$name.py" > "$log"
    cmp "$log" "receipts/$name.base.log"
    echo "verify_$name.py ${flags[*]} RC=0 SHA256=$(sha256sum "$log" | cut -d' ' -f1)"
  done
done
