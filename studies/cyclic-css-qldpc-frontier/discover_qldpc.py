"""Screen multiple algebraic ensembles and replay the two cyclic searches."""


class VerificationError(Exception):
    """Raised when an exact verification check fails."""

import json
import random
import subprocess
import sys
import tempfile
from pathlib import Path
from fractions import Fraction
from itertools import product

sys.path.insert(0, str(Path(__file__).resolve().parent))
from codes import BASE, ROOT, LIFTS, shift_space, mask, bits, echelon, quotient
from distance import check_word


def groups():
    # (u,v) represents x^u y^v, y x y^-1 = x^r, y^b = x^c.
    for label, a, b, r, c in [
        ("D18", 18, 2, -1, 0),
        ("Dic9", 18, 2, -1, 9),
        ("Q32", 16, 2, -1, 8),
        ("C13_by_C3", 13, 3, 3, 0),
        ("shear_8_5_3", 8, 5, 1, 3),
        ("coprime_5_7", 5, 7, 1, 0),
    ]:
        if not (pow(r, b, a) == 1 and c * (r - 1) % a == 0):
            raise VerificationError("discover_qldpc.py:27: pow(r, b, a) == 1 and c * (r - 1) % a == 0")

        def mul(x, y, a=a, b=b, r=r, c=c):
            u, v = x
            j, k = y
            return ((u + pow(r, v, a) * j + c * ((v + k) // b)) % a, (v + k) % b)

        yield label, list(product(range(a), range(b))), mul

    def heis(x, y):
        a, b, c = x
        u, v, w = y
        return (a + u) % 3, (b + v) % 3, (c + w + a * v) % 3

    yield "Heisenberg_3", list(product(range(3), repeat=3)), heis
    yield (
        "trivariate_3_3_4",
        list(product(range(3), range(3), range(4))),
        lambda x, y: tuple((i + j) % m for i, j, m in zip(x, y, (3, 3, 4))),
    )


def two_block(elements, mul, A, B):
    idx = {x: i for i, x in enumerate(elements)}
    t = len(elements)
    left = [[idx[mul(a, x)] for a in A] for x in elements]
    right = [[idx[mul(x, b)] for b in B] for x in elements]

    def transpose(M):
        r = [[] for _ in range(t)]
        for i, u in enumerate(M):
            for j in u:
                r[j].append(i)
        return r

    def join(U, V):
        return [u + [t + j for j in v] for u, v in zip(U, V)]

    return 2 * t, join(left, right), join(transpose(right), transpose(left))


def product_lift(p, A, B):
    """Square 2 by 2 polynomial blocks over GF(2)[C_p]."""

    def q(i, j, x):
        return (2 * i + j) * p + x % p

    X, Z = [], []
    for i, j, x in product(range(2), range(2), range(p)):
        X.append(
            [q(k, j, x + s) for k in range(2) for s in A[i][k]]
            + [4 * p + q(i, k, x - s) for k in range(2) for s in B[k][j]]
        )
        Z.append(
            [q(i, k, x + s) for k in range(2) for s in B[j][k]]
            + [4 * p + q(k, j, x - s) for k in range(2) for s in A[k][i]]
        )
    return 8 * p, X, Z


def screen():
    rng = random.Random(471515)
    families = {}

    def draw(t, w):
        return [0] + sorted(rng.sample(range(1, t), w // 2 - 1))

    def record(label, spec, code, w):
        n, x, z = code
        f = families.setdefault(
            label + "-w" + str(w), dict(sampled=0, positive_k=0, shortlist=[])
        )
        f["sampled"] += 1
        if not (all(len(set(r)) == len(r) == w for r in x + z)):
            raise VerificationError("discover_qldpc.py:100: all(len(set(r)) == len(r) == w for r in x + z)")
        X, Z = map(lambda rows: list(map(mask, rows)), (x, z))
        if not (all(not (u & v).bit_count() % 2 for u in X for v in Z)):
            raise VerificationError("discover_qldpc.py:102: all(not (u & v).bit_count() % 2 for u in X for v in Z)")
        k = n - len(echelon(X)) - len(echelon(Z))
        if k:
            f["positive_k"] += 1
            f["shortlist"].append((k, spec, code))

    for label, elts, mul in groups():
        for w in [6, 8]:
            for _ in range(240):
                A, B = ([elts[i] for i in draw(len(elts), w)] for j in range(2))
                record(label, [A, B], two_block(elts, mul, A, B), w)
    for w in [6, 8]:
        for _ in range(240):
            p = 13

            def block():
                return [
                    [
                        sorted(rng.sample(range(p), w // 2 - 1 if i == j else 1))
                        for j in range(2)
                    ]
                    for i in range(2)
                ]

            A, B = block(), block()
            record("LP_2x2_C13", [A, B], product_lift(p, A, B), w)
    for f in families.values():
        ranked = sorted(f.pop("shortlist"), key=lambda z: -z[0])[:12]
        best = Fraction(0)
        for k, spec, (n, x, z) in ranked:
            candidates = []
            for sector, g, h in [("X", x, z), ("Z", z, x)]:
                H, G = list(map(mask, h)), list(map(mask, g))
                for v in quotient(H, G, n):
                    while True:
                        u = min([v] + [v ^ r for r in G], key=int.bit_count)
                        if u == v:
                            break
                        v = u
                    candidates.append((v.bit_count(), sector, list(bits(v))))
            d, s, word = min(candidates)
            check_word(word, x if s == "Z" else z, z if s == "Z" else x, n)
            score = Fraction(k * d * d, n)
            if score > best:
                best = score
                f["screen_only"] = dict(
                    n=n, k=k, upper=d, sector=s, word=word, specification=spec
                )
    return families


def sweep(binary, name):
    p, coeff, d, _ = LIFTS[name]
    l, w = (8, 8) if name == "Q20" else (12, 6)
    method = "grid" if name == "P24" else "random"
    size = p**4 if method == "grid" else 18000
    args = [l, w, p, d, len(coeff), size, method, *BASE[str(l)]["columns"]]
    for vector in shift_space(l):
        args.extend(vector)
    raw = subprocess.check_output(
        [str(binary)], input=" ".join(map(str, args)) + "\n", text=True
    )
    hits = []
    for line in raw.splitlines():
        kind, *values = line.split()
        u = list(map(int, values))
        if kind == "hit":
            hits.append(dict(index=u[0], coefficients=u[1:]))
        else:
            trials, passed, kept = u
    if not (kept == len(hits) and hits[0]["coefficients"] == coeff):
        raise VerificationError("discover_qldpc.py:172: kept == len(hits) and hits[0][\"coefficients\"] == coeff")
    return dict(
        method=method,
        draws=size,
        after_normalization=trials,
        no_four_cycles=passed,
        target=d,
        passing_draws=hits,
    )


def main():
    result = {"other_ensembles": screen(), "cyclic": {}}
    with tempfile.TemporaryDirectory() as tmp:
        binary = Path(tmp) / "sweep"
        subprocess.run(
            ["g++", "-O3", "-std=c++17", str(ROOT / "sweep.cpp"), "-o", str(binary)],
            check=True,
        )
        for name in LIFTS:
            s = sweep(binary, name)
            result["cyclic"][name] = s
            print(name, len(s["passing_draws"]), "passing draws", flush=True)
    (ROOT / "search.json").write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    main()
