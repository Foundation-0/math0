"""Exercise all six verifier modes and check the exact output bytes."""

import hashlib
import subprocess
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "python"))

from common import check
from verify import decode


def main():
    raw = (ROOT / "data/certificates.jsonl").read_bytes()
    lines = raw.splitlines(keepends=True)
    rows = [decode(s) for s in lines[1:]]
    counts = Counter(r[0] for r in rows)
    check(decode(lines[0]) == [1, 1, [[t, n] for t, n in sorted(counts.items())]])
    places = set()
    fields = {13: 2, 40: 5, 41: 3}
    for r in rows:
        if r[0] in fields:
            places.update(place[0] for place in r[fields[r[0]]] if place[0] != 0)
        elif r[0] != 14:
            places.add(r[1])
    check(places == {r[1] for r in rows if r[0] == 14 and r[2]}, "prime inventory")
    print(f"{len(counts)} families, {len(rows)} records, {len(places)} primes")
    print(" ".join(f"{t}={n}" for t, n in sorted(counts.items())))
    expected = (hashlib.sha256(raw).hexdigest() + "\n").encode()
    modes = ["-I -B", "-I -O -B", "-I -B -W error", "-I -O -B -W error"]
    commands = [["python3", *opts.split(), "python/verify.py"] for opts in modes]
    commands += [["build/verify"], ["build/verify-san"]]
    for command in commands:
        run = subprocess.run(command, cwd=ROOT, capture_output=True)
        check(run.returncode == 0 and run.stderr == b"" and run.stdout == expected,
              f"{command} failed, {run.stdout!r} {run.stderr!r}")
        print(" ".join(command), run.stdout.decode().strip())


if __name__ == "__main__":
    main()
