"""Translate the public JSONL records to decimal inputs for the C kernels."""

import json
from math import lcm
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def records(file):
    with (ROOT / "data" / file).open(encoding="utf-8") as stream:
        for line in stream:
            yield json.loads(line)


def flat(M):
    return [x for row in M for x in row]


def identities(P, Q):
    yield ["I", len(P), *flat(P), *flat(Q)]
    yield ["I", len(P), *flat(Q), *flat(P)]


def residual(A, x, b):
    return ["R", len(A), len(A[0]), *flat(A), *x, *b]


def relations(A, W, H):
    for x, b in zip(zip(*W), zip(*H), strict=True):
        yield residual(A, x, b)


def stream():
    matrices = {}
    for f in records("forms.jsonl"):
        A = matrices[f["name"]] = f["A"]
        s = f["smith"]
        yield from identities(s["U"], s["Ui"])
        yield from identities(s["V"], s["Vi"])
        yield ["S", len(A), len(A[0]), *flat(s["U"]), *flat(A), *flat(s["V"]), *flat(s["S"])]
        for side in ("column", "row"):
            cert = f[side]
            W, Wi, H = cert["W"], cert["Wi"], cert["H"]
            yield from identities(W, Wi)
            M = A
            if side == "row":
                M, W, Wi, H = (list(zip(*X)) for X in (M, W, Wi, H))
            yield from relations(M, W, H)
            yield from relations(H, Wi, M)

    for system in records("systems.jsonl"):
        A, b, ans = matrices[system["name"]], system["b"], system["answer"]
        if ans["kind"] == "integer":
            yield residual(A, ans["x"], b)
        elif ans["kind"] == "torsion":
            yield ["F", len(A), len(A[0]), *flat(A), *b, *ans["num"], ans["den"]]
            # Clear rational denominators. The C engine checks this equation too.
            scale = lcm(*(d for _, d in ans["q"]))
            yield residual(A, [a * (scale // d) for a, d in ans["q"]], [scale * v for v in b])
        elif ans["kind"] == "inconsistent":
            yield residual(list(zip(*A)), ans["left"], [0] * len(A[0]))
            pairing = sum(x * y for x, y in zip(ans["left"], b, strict=True))
            if pairing == 0:
                raise ValueError("vanishing left pairing")
            yield residual([b], ans["left"], [pairing])
        else:
            raise ValueError("unknown system type")


if __name__ == "__main__":
    rows = list(stream())
    print(len(rows))
    for row in rows:
        print(*row)
