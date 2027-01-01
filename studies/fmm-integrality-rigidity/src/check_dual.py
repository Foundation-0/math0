"""Replay a mod-four obstruction by evaluating the dual, without elimination."""

import json
from pathlib import Path
from itertools import product
import runpy


def validate(cert, verify):
    if "masks" in cert:
        rows = cert["masks"]
        if any(
            len(t) != 3 or not all(type(x) is int and 0 < x < 65536 for x in t)
            for t in rows
        ):
            raise ValueError("bad binary factors")
        d = dict(shape=[4] * 3, rank=48, ring="F2")
        for mode, k in enumerate("UVW"):
            d[k] = [[int(x) for x in f"{row[mode]:016b}"[::-1]] for row in rows]
    else:
        d = json.loads(Path("schemes", cert["name"] + ".json").read_text())
    if cert["mu_zero"]:
        if d["ring"] != "ZT" or cert["dual"] is not None:
            raise ValueError("missing exact control")
        verify(d)
        return
    result = verify(d)
    if any(result[k] != cert[k] for k in result):
        raise ValueError("wrong verification metadata")
    n, m, p = d["shape"]
    A, B, C = n * m, m * p, p * n
    dual = int(cert["dual"], 16)
    if dual <= 0 or dual.bit_length() > A * B * C:
        raise ValueError("bad witness")
    weights = [int(c) for c in bin(dual)[2:].zfill(A * B * C)[::-1]]

    def pairing(i, j, k):
        return weights[(i * B + j) * C + k]

    e = -sum(
        pairing(i * m + j, j * p + k, k * n + i)
        for i, j, k in product(range(n), range(m), range(p))
    )
    for term in zip(*map(d.get, "UVW")):
        u, v, w = ([i for i, x in enumerate(row) if x] for row in term)
        e += sum(pairing(i, j, k) for i in u for j in v for k in w)
        if any(sum(pairing(i, j, k) for j in v for k in w) % 2 for i in range(A)):
            raise ValueError("U derivative")
        if any(sum(pairing(i, j, k) for i in u for k in w) % 2 for j in range(B)):
            raise ValueError("V derivative")
        if any(sum(pairing(i, j, k) for i in u for j in v) % 2 for k in range(C)):
            raise ValueError("W derivative")
    if e % 4 != 2:
        raise ValueError("wrong residual")


if __name__ == "__main__":
    check = runpy.run_path(str(Path(__file__).with_name("verify.py")))["check"]
    records = list(map(json.loads, Path("results/lift.jsonl").read_text().splitlines()))
    for record in records:
        validate(record, check)
    print("Verified", len(records), "lift tests")
