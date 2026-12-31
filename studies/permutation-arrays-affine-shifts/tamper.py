"""Reject six corruptions of every array in three interpreter modes and in replay."""
from pathlib import Path
import struct
from subprocess import run, PIPE
import sys
from tempfile import TemporaryDirectory


def damage(raw):
    n, d, m = struct.unpack_from("<HHH", raw)
    row = struct.Struct(f"<{n}H")
    start = 6
    mid = start+row.size
    end = mid+row.size
    a = list(row.unpack_from(raw, start))
    b = row.unpack_from(raw, mid)
    # Force two matches with the second row by permuting images in the first.
    for i in (0, 1):
        j = a.index(b[i])
        a[i], a[j] = a[j], a[i]
    if len(set(a)) != n or a == list(b) or sum(x == y for x, y in zip(a, b)) < 2:
        raise RuntimeError("invalid adversarial example")
    yield "agreement", raw[:start]+row.pack(*a)+raw[mid:]
    yield "duplicate", raw[:mid]+raw[start:mid]+raw[end:]
    yield "symbol", raw[:6]+raw[8:10]+raw[8:]
    yield "distance", struct.pack("<3H", n, d-1, m)+raw[6:]
    yield "short", raw[:-2]
    yield "trailing", raw+b"\0\0"


def main(binary, arrays):
    trials = 0
    with TemporaryDirectory() as folder:
        for pa in sorted(Path(arrays).glob("*.pa")):
            test = Path(folder)/pa.name
            good = run([binary, "--check", str(pa)], capture_output=True)
            if good.returncode or not good.stdout.startswith(pa.stem.encode()+b" "):
                raise RuntimeError(("positive control", pa))
            for why, blob in damage(pa.read_bytes()):
                test.write_bytes(blob)
                result = run([binary, "--check", str(test)], capture_output=True)
                if result.returncode != 1 or result.stderr != b"invalid certificate\n":
                    raise RuntimeError((pa, why, "replay"))
                trials += 1
                for program in ("oracle_a.py", "oracle_b.py"):
                    for opts in (("-I", "-B"), ("-I", "-O", "-B"), ("-I", "-B", "-W", "error")):
                        result = run([sys.executable, *opts, program, str(test)],
                                     stdout=PIPE, stderr=PIPE)
                        if result.returncode != 1 or b"ValueError:" not in result.stderr:
                            raise RuntimeError((pa, why, program, opts, result.stderr))
                        trials += 1
    if trials != 882:
        raise RuntimeError("incomplete tests")
    print(trials, "rejections")


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2])
