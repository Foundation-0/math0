"""Exercise semantic forgeries as complete JSON records through the public reader."""

from collections import Counter
from copy import deepcopy
from hashlib import sha256
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import certificates
from forms import transform
from native import Kernel


def changes(r):
    kind = r["kind"]
    if kind == "class_group":
        forged = deepcopy(r)
        forged["forms"][0] = transform(r["forms"][0], [1, 1, 0, 1])
        yield forged  # Same discriminant and class, unreduced.
        yield dict(r, bound=r["bound"] + 1)
        yield dict(r, invariants=[1])
        for i, row in enumerate(r["witnesses"]):
            for j, entry in enumerate(row):
                for scale in (-1, 2):
                    forged = deepcopy(r)
                    p, q, u, v = entry["reduction"]
                    forged["witnesses"][i][j]["reduction"] = [scale*p, q, scale*u, v]
                    yield forged
                forged = deepcopy(r)
                forged["witnesses"][i][j]["product"][2] += 1
                yield forged
                if len(row) > 1:
                    forged = deepcopy(r)
                    forged["table"][i][j] = (r["table"][i][j] + 1) % len(row)
                    yield forged
    elif kind == "factorization":
        yield dict(r, obstructions=r["obstructions"][:1])
        yield dict(r, obstructions=[[2, [1]], [3, [2]]])
        yield dict(r, factors=r["factors"][:1] * 2)
        yield dict(r, norms=[[4, 9], [5, 7]])
    elif kind == "pell":
        x, y = r["positive"]
        # The square of a genuine unit still has norm one.
        yield dict(r, positive=[x*x + r["d"]*y*y, 2*x*y])
        yield dict(r, period=r["period"] * 2)
        yield dict(r, period=r["period"][:-1])
        for i in range(len(r["period"])):
            forged = deepcopy(r)
            forged["period"][i] += 1
            yield forged
        for i in range(len(r["convergents"])):
            forged = deepcopy(r)
            forged["convergents"][i][1] += 1
            yield forged
        if not r["negative"]:
            yield dict(r, negative=[1, 1], obstruction=[])
            yield dict(r, obstruction=[])
        else:
            yield dict(r, negative=[])
        if r["binary64"]:
            yield dict(r, binary64=dict(r["binary64"], residual=1))
            yield dict(r, binary64=dict(r["binary64"], false_positive=[x, y, 1]))
    elif kind == "cyclotomic":
        for i in range(len(r["coefficients"])):
            forged = deepcopy(r)
            forged["coefficients"][i] += 1
            yield forged
        if r["frobenius"]:
            yield dict(r, frobenius=r["frobenius"][:-1])
            forged = deepcopy(r)
            forged["frobenius"][0][1] = 0
            yield forged
    elif kind == "bernoulli":
        yield dict(r, numerator=r["numerator"] + 1)
        yield dict(r, denominator=r["denominator"] + 1)
        yield dict(r, numerator=2*r["numerator"], denominator=2*r["denominator"])
    elif kind == "kummer":
        for i in range(len(r["residues"])):
            forged = deepcopy(r)
            forged["residues"][i][1] += 1
            yield forged
        if r["obstructions"]:
            yield dict(r, status="regular", obstructions=[])
            forged = deepcopy(r)
            forged["obstructions"][0][1] += 1
            yield forged
        else:
            yield dict(r, status="irregular")


def reject(function, *args):
    try:
        function(*args)
    except ValueError:
        return
    raise RuntimeError(f"accepted corruption in {function.__name__}: {str(args)[:160]}")


def main():
    bundle = certificates.load()
    kernel = Kernel.built()
    kernel.cross_check(bundle)
    counts, seen = Counter(), set()
    native = 0
    for r in bundle:
        kind = r["kind"]
        for forged in changes(r):
            line = certificates.encode(forged)
            digest = sha256(line).digest()
            if digest in seen:
                raise RuntimeError("duplicate corruption")
            seen.add(digest)
            reject(certificates.decode, line)
            counts[kind] += 1
            if kind == "cyclotomic" and forged["coefficients"] != r["coefficients"]:
                reject(kernel.polynomial, r["n"], forged["coefficients"])
                native += 1
            if kind == "pell" and any(r[k] != forged[k] for k in
                                      ("negative", "positive", "period", "convergents")):
                reject(kernel.solution, forged)
                native += 1
            if kind == "bernoulli":
                rows = [forged if item is r else item for item in bundle
                        if item["kind"] == "bernoulli"]
                reject(kernel.rationals, rows)
                native += 1
            if kind == "class_group":
                for i, row in enumerate(r["witnesses"]):
                    for j, witness in enumerate(row):
                        other = forged["witnesses"][i][j]
                        k = forged["table"][i][j]
                        if other != witness or k != r["table"][i][j]:
                            reject(kernel.product, r["forms"][i], r["forms"][j],
                                   other, r["forms"][k])
                            native += 1
    if len(seen) < 500 or set(counts) != set(certificates.DOMAINS):
        raise RuntimeError("inadequate corruption coverage")
    print(f"Rejected {len(seen)}/{len(seen)} corrupt records", dict(counts))
    print(f"Native interface also rejected {native}/{native} arithmetic corruptions")


if __name__ == "__main__":
    main()
