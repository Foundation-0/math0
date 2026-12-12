"""Exercise both trust boundaries on every witness and every invalid input."""

from collections import Counter
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / "tests")]

from stepanov import bench, codec
from stepanov.algebra import Field, Poly, check, nullvector
from stepanov.construct import construct
from faults import all_faults


def algebra():
    for p, mod in ((2, [1, 1, 0, 0]), (3, [1, 1, 0]), (5, [2, 0]), (29, [0])):
        F = Field(p, mod)
        x, y = Poly(F, {(1, 0): 1}), Poly(F, {(0, 1): 1})
        one = x**0
        for a in F.elements:
            check(F.power(a, F.q) == a, "Frobenius")
            if a:
                check(F.mul[a][F.inv[a]] == 1, "inverse")
        for e in (p, F.q):
            z = (x + y)**e
            check(z.data == (x**e + y**e).data, "freshman power")
            check(all(not z.hasse(i).data for i in range(1, e)), "premature jet")
            check(z.hasse(e).data == z.hasse(0, e).data == one.data, "lost jet")
        # A mixed bivariate expansion checked by translation, without factorials.
        a = F.q-1
        poly = (x + y.shift(scale=a) + one)**(p+1)
        tx, ty = F.q//2, 2
        value = 0
        for i in range(p+2):
            for j in range(p+2-i):
                z = poly.hasse(i, j).evaluate(a, 1)
                term = F.mul[F.power(tx, i)][F.power(ty, j)]
                value = F.add[value][F.mul[term][z]]
        check(value == poly.evaluate(F.add[a][tx], F.add[1][ty]), "translation")
        check(nullvector([[1, 0], [0, 1]], 2, F) is None, "full rank")
        check(nullvector([[1, a]], 2, F) == [F.neg[a], 1], "dependence")
    for params in (("quad", 5, [0], [0, 0, 0, 1], 1), ("as", 7, [0], [0, 1], 2),
                   ("quad", 5, [1, 0], [1, 0, 0, 1], 1)):
        try:
            construct(*params)
        except ValueError:
            continue
        raise RuntimeError("invalid construction accepted")


def native(binary, path, valid, label):
    result = subprocess.run([binary, path], capture_output=True, timeout=20, check=False)
    if valid:
        ok = result.returncode == 0 and result.stdout == b"verified\n" and not result.stderr
    else:
        ok = (result.returncode == 1 and not result.stdout and
              result.stderr.startswith(b"reject: ") and result.stderr.count(b"\n") == 1)
        if label.startswith("coherent-jet"):
            ok = ok and result.stderr == b"reject: local Hasse coefficient\n"
    if not ok:
        raise RuntimeError(f"{binary.name} {label} exit {result.returncode}: "
                           f"{result.stdout!r} {result.stderr!r}")


def run(binaries):
    check(binaries, "supply a C verifier")
    algebra()
    records = {}
    digest = sha256()
    for path in sorted((ROOT / "certificates").glob("*.json")):
        raw = path.read_bytes()
        records[path.stem] = codec.verify(raw)
        digest.update(raw)
        for binary in binaries:
            native(binary, path, True, path.stem)
    check(bench.audit(records) == (ROOT / "AUDIT.md").read_bytes(), "ledger mismatch")
    counts = Counter(r["kind"] for r in records.values())
    check(counts == {"curve": 41, "kakeya": 9, "slice": 2}, "benchmark coverage")
    print("accepted", dict(sorted(counts.items())), digest.hexdigest())
    seen, labels = set(), set()
    digest = sha256()
    counts.clear()
    with TemporaryDirectory() as temp:
        path = Path(temp) / "fault.json"
        for kind, name, raw in all_faults(records):
            key = sha256(raw).digest()
            check(key not in seen and (kind, name) not in labels, f"duplicate fault {name}")
            seen.add(key)
            labels.add((kind, name))
            digest.update(key)
            try:
                codec.verify(raw)
            except ValueError as exc:
                if name.startswith("coherent-jet"):
                    check(str(exc) == "nonzero local jet", "wrong rejection reason")
            else:
                raise RuntimeError(f"Python accepted {name}")
            path.write_bytes(raw)
            for binary in binaries:
                native(binary, path, False, name)
            counts[kind] += 1
    check(len(seen) >= 80, "insufficient negative coverage")
    print("rejected", dict(sorted(counts.items())), digest.hexdigest())
    print(f"{len(records)} accepted, {len(seen)}/{len(seen)} rejected per verifier")


if __name__ == "__main__":
    run([Path(s).resolve() for s in sys.argv[1:]])
