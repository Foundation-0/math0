"""Test rejection of corrupt data, wrong verdicts and algebraic faults."""

from collections import Counter
from copy import deepcopy
import hashlib
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
if __name__ == "__main__":
    sys.path.insert(0, str(ROOT))

import artin
import burau
import dag_check
import examples
import fox
import garside
import verify


def rejected(category, operation, *args):
    try:
        operation(*args)
    except (ValueError, ArithmeticError):
        counts[category] += 1
        return
    raise RuntimeError(f"mutation survived in {category}, {operation.__name__}")


def records(data):
    # Reach the mathematical checks by falsifying BOTH verdicts together.
    for row, pair in zip(data["relations"], examples.pairs()):
        wrong = pair._replace(equal=not pair.equal)
        rejected("verdict", verify.verify_pair, dict(row, equal=wrong.equal), wrong)
    # Every field of each record schema, including a bool/int substitution.
    for suite, (inputs, check) in verify.SUITES.items():
        row, case = data[suite][0], next(inputs())
        check(row, case)
        for key, value in row.items():
            new = {"nodes": [[1, -1]], "roots": [0], "equal": 1}.get(key)
            if new is None:
                new = value + [0] if isinstance(value, list) else "corrupt"
            rejected("field", check, dict(row, **{key: new}), case)
        rejected("schema", check, dict(row, extra=True), case)
        rejected("schema", verify.verify, dict(data, **{suite: data[suite][:-1]}))


def files():
    with TemporaryDirectory() as directory:
        root = Path(directory)
        (root / "data").mkdir()
        for source in (ROOT / "data").iterdir():
            (root / "data" / source.name).write_bytes(source.read_bytes())
        manifest = root / "SHA256SUMS"
        original = (ROOT / "SHA256SUMS").read_bytes()
        manifest.write_bytes(original)
        verify.load(root)
        manifest.write_bytes(original[:-1])
        rejected("files", verify.load, root)
        manifest.write_bytes(original)
        target = root / "data/closures.jsonl"
        raw = target.read_bytes()
        bad = raw.replace(b'"writhe":3', b'"writhe":9', 1)
        target.write_bytes(bad)
        rejected("files", verify.load, root)
        # Re-sign the altered bytes. The content must fail after integrity succeeds.
        def digest(x):
            return hashlib.sha256(x).hexdigest().encode("ascii")
        manifest.write_bytes(original.replace(digest(raw), digest(bad)))
        rejected("files", verify.verify, verify.load(root))
        target.write_bytes(raw.replace(b'{"alexander"', b'{"n":2,"alexander"', 1))
        rejected("files", verify.load, root)
        target.write_bytes(raw)
        manifest.write_bytes(original)
        (root / "data/extra.jsonl").touch()
        rejected("files", verify.load, root)


def faults(data):
    for f in (artin.images, artin.compressed, burau.reduced, burau.unreduced, garside.normal):
        for bad in (0, -3, 3, True, 1.0):
            rejected("letter", f, 3, (bad,))
    for row in data["kernels"]:
        n, w, nodes, roots = (row[key] for key in ("n", "word", "nodes", "roots"))
        dag_check.validate(n, w, nodes, roots)
        for last in ((1, -1), (1, 0), (1, n + len(nodes)), (True, 2)):
            rejected("dag", dag_check.validate, n, w, nodes[:-1] + [last], roots)
        for bad in ([-roots[0]] + roots[1:], [1] + roots[1:], list(range(1, n + 1))):
            rejected("dag", dag_check.validate, n, w, nodes, bad)
        # Change the generator index while keeping the writhe zero.
        wrong = (1 if w[0] > 0 else -1) * (2 if abs(w[0]) == 1 else 1)
        altered = (wrong,) + tuple(w[1:])
        for d, fn in ((n, burau.unreduced), (n - 1, burau.reduced)):
            if fn(n, altered) == burau.identity(d):
                raise ArithmeticError("kernel word mutation survived")
            counts["kernel"] += 1
        # The identity is also in the matrix kernel, but has no Artin witness.
        rejected("kernel", dag_check.validate, n, (), [], list(range(1, n + 1)))
        corrupt = deepcopy(row)
        corrupt["unreduced"][0][1] = [[-2, 1]]
        rejected("fox", fox.verify, n, corrupt)
    # A determinant-one shear invisible at every native point and both units.
    shear = burau.identity(4)
    p = {0: 1}
    points = (-3, -2, -1, 1, 2, 3, 5)
    for t in points:
        p = burau.mul(p, {0: -t, 1: 1})
    if any(sum(c * t**e for e, c in p.items()) for t in points) or not p:
        raise ArithmeticError("bad shear")
    shear[0][1] = p
    if burau.determinant(shear) != {0: 1}:
        raise ArithmeticError("bad shear determinant")
    unit = tuple(range(1, 6))
    rejected("matrix", verify.check_matrices, 5, (), 0, unit, burau.identity(5), shear)
    rejected("matrix", verify.check_matrices, 5, (), 2, unit, burau.identity(5), burau.identity(4))
    rejected("matrix", verify.preserve_form, [[2, 0], [0, 1]], True)
    rejected("matrix", burau.divide_geometric, {-1: 1, 1: 1}, 2)
    rejected("matrix", burau.alexander, burau.identity(2))
    for pair in examples.pairs():
        if pair.kind in {"adjacent", "far", "flip", "central", "pure"}:
            # Reverse one crossing in the right side. Each representation must detect it.
            bad = (-pair.right[0],) + pair.right[1:]
            for fn in (artin.images, burau.reduced, burau.unreduced, garside.normal):
                if fn(pair.n, bad) == fn(pair.n, pair.left):
                    raise RuntimeError(f"crossing mutation survived in {fn.__name__}")
                counts["crossing"] += 1


counts = Counter()
if __name__ == "__main__":
    dataset = verify.load(ROOT)
    records(dataset)
    files()
    faults(dataset)
    print("Python mutations rejected", sum(counts.values()), dict(counts))
