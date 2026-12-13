"""Deterministic JSON Lines export. Run the separate verifier after generation."""

import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
if __name__ == "__main__":
    sys.path.insert(0, str(ROOT))

import artin
import burau
import examples
import garside


def matrix(m):
    return [[sorted(p.items()) for p in row] for row in m]


def record(n, word, large=False):
    permutation = list(range(1, n + 1))
    for g in word:
        j = abs(g)
        permutation[j - 1], permutation[j] = permutation[j], permutation[j - 1]
    row = dict(n=n, word=word, writhe=sum(1 if g > 0 else -1 for g in word),
               permutation=permutation, normal=garside.normal(n, word),
               reduced=matrix(burau.reduced(n, word)),
               unreduced=matrix(burau.unreduced(n, word)))
    if large:
        nodes, roots, lengths = artin.compressed(n, word)
        row.update(nodes=nodes, roots=roots, lengths=lengths)
    else:
        row.update(images=artin.images(n, word))
    return row


def relations():
    for pair in examples.pairs():
        row = record(pair.n, pair.left)
        row.update(kind=pair.kind, right=pair.right, equal=pair.equal)
        yield row


def closures():
    for name, n, word, _ in examples.knots():
        row = record(n, word)
        numerator, quotient, polynomial = burau.alexander(burau.reduced(n, word))
        row.update(knot=name, numerator=sorted(numerator.items()),
                   quotient=sorted(quotient.items()), alexander=sorted(polynomial.items()))
        yield row


def kernels():
    for name, n, a, b in examples.kernels():
        row = record(n, examples.commutator(a, b), large=True)
        row.update(construction=name, a=a, b=b)
        yield row


def main():
    (ROOT / "data").mkdir(exist_ok=True)
    manifest = []
    for build in (closures, kernels, relations):
        name = f"data/{build.__name__}.jsonl"
        lines = (json.dumps(row, sort_keys=True, separators=(",", ":")) + "\n" for row in build())
        content = "".join(lines).encode("ascii")
        (ROOT / name).write_bytes(content)
        manifest.append(f"{hashlib.sha256(content).hexdigest()}  {name}\n")
        print(name, content.count(b"\n"), "records")
    (ROOT / "SHA256SUMS").write_bytes("".join(manifest).encode("ascii"))


if __name__ == "__main__":
    main()
