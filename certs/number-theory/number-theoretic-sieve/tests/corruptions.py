"""Deterministic attacks on individual certificate lines, including nested proofs."""

from collections import Counter
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from src import corpus

# Include units, prime powers, square-free numbers and highly composite indices.
INDICES = {
    1, 2, 3, 4, 6, 8, 9, 12, 16, 25, 30, 36, 49, 60, 97, 105,
    121, 210, 256, 343, 420, 561, 625, 720, 1001, 1729, 2310, 5040,
    8192, 9240, 9973, 10000,
}


def controls():
    """Verify every selected unmodified row before using it as a starting point."""
    with corpus.DATA.open("rb") as stream:
        for line in stream:
            row = json.loads(line)
            kind, n = row["kind"], row["n"]
            if kind == "dirichlet" and n not in INDICES:
                continue
            if kind == "cyclotomic_block" and n not in (106, 206, 6506, 7906, 9906):
                continue
            if kind == "sieve" and n > 100_000:
                continue
            yield corpus.parse(line)


def tree_errors(node):
    """Alter exactly one witness or prime exponent at every depth."""
    if node["kind"] == "pratt":
        n = node["n"]
        # Squaring a generator preserves Fermat but destroys full order.
        yield dict(node, g=pow(node["g"], 2, n) if n > 2 else True)
    factors = node["factors"]

    def replace(i, entry):
        return dict(node, factors=factors[:i] + [entry] + factors[i + 1:])

    for i, factor in enumerate(factors):
        yield replace(i, dict(factor, e=factor["e"] + 1))
        for child in tree_errors(factor["proof"]):
            yield replace(i, dict(factor, proof=child))


def forgeries(row):
    kind, n = row["kind"], row["n"]
    if kind == "dirichlet":
        for key in ("mu", "phi", "rad_pp", "sigma0", "sigma1"):
            yield dict(row, **{key: row[key] + 1})
        a, b = row["density"]
        yield dict(row, density=[a, b + 1])
        yield dict(row, density=[2 * a, 2 * b])
    elif kind == "cyclotomic":
        coefficients = row["coefficients"].copy()
        i = 7 if n == 105 else len(coefficients) // 2
        coefficients[i] += 1
        yield dict(row, coefficients=coefficients)
    elif kind == "cyclotomic_block":
        yield dict(row, sha256=row["sha256"][::-1])
        yield dict(row, end=row["end"] + 1)
        yield dict(row, height=row["height"] + 1)
    elif kind in ("pratt", "pocklington", "insufficient"):
        yield from tree_errors(row)
        yield dict(row, factors=row["factors"][:-1])
        yield dict(row, factors=row["factors"] * 2)
        if kind == "pocklington":
            yield dict(row, F=row["R"], R=row["F"])
            yield dict(row, R=row["R"] + 1)
        if kind == "insufficient":
            # All order checks pass for this composite. Only the size bound fails.
            bad = dict(row, kind="pocklington")
            del bad["divisor"]
            yield bad
            yield dict(row, divisor=row["divisor"] + 1)
            # Fermat passes and the residue differs from one, but the gcd is 13.
            first, second = row["factors"]
            yield dict(row, factors=[dict(first, a=27), second])
    elif kind in ("carmichael", "pseudoprime"):
        primes = row["primes"]
        yield dict(row, primes=primes[::-1])
        yield dict(row, primes=[primes[0]] + primes)
        yield dict(row, witness=n - 1)
        yield dict(row, witness=primes[0])
        if kind == "carmichael":
            yield dict(row, units=row["units"] - 1)
        else:
            yield dict(row, passes=row["passes"] + [row["witness"]])
            yield dict(row, witness=row["passes"][-1])
    elif kind == "binary64":
        yield dict(row, rounded=row["exact"])
        yield dict(row, rounded=row["rounded"] - 1)
        yield dict(row, exact=row["rounded"])
        yield dict(row, fermat=1)
        yield dict(row, a=row["a"] - 1)
        yield dict(row, proof=dict(row["proof"], g=1))
    elif kind == "sieve":
        for key in ("pi", "mertens", "summatory"):
            yield dict(row, **{key: row[key] - 1})
    elif kind == "miller_rabin":
        yield dict(row, prime=not row["prime"])
        yield dict(row, prime=int(row["prime"]))
    else:
        raise ValueError(f"unhandled control {kind}")


def malformed(row):
    """Exercise schema, framing and JSON ambiguities on each record kind."""
    yield corpus.encode(dict(row, n=str(row["n"])))
    yield corpus.encode(dict(row, n=True))
    yield corpus.encode(dict(row, extra=0))
    yield corpus.encode({k: v for k, v in row.items() if k != "kind"})
    line = corpus.encode(row)
    yield line[:-1]
    yield line[:-1] + b"\r\n"
    yield line + line
    yield b" " + line
    yield b'{"n":0,' + line[1:]  # Duplicate key, even if final value is unchanged.
    for token in (b"NaN", b"Infinity", b"1.0", b"1e500", b"9" * 41):
        yield line.replace(b'"n":' + str(row["n"]).encode(), b'"n":' + token)


def cases():
    covered = set()
    for row in controls():
        kind = row["kind"]
        for bad in forgeries(row):
            yield kind, corpus.encode(bad)
        if kind not in covered:
            covered.add(kind)
            for line in malformed(row):
                yield "format", line
    yield "format", b"[" * 2048 + b"0" + b"]" * 2048 + b"\n"
    yield "format", b'{"n":' + b"1" * corpus.MAX_ROW + b"}\n"
    yield "format", b'{"kind":"\xff"}\n'


def main():
    seen = set()
    rejected = Counter()
    for category, line in cases():
        if line in seen:
            raise RuntimeError(f"duplicate corruption in {category}")
        seen.add(line)
        try:
            corpus.parse(line)
        except ValueError:
            rejected[category] += 1
        else:
            raise RuntimeError(f"accepted corruption in {category} at case {len(seen)}")
    expected = dict(dirichlet=224, cyclotomic=105, cyclotomic_block=15, pratt=66,
                    pocklington=38, insufficient=11, carmichael=35, pseudoprime=24,
                    binary64=6, sieve=33, miller_rabin=78, format=157)
    if rejected != expected:
        raise RuntimeError(f"unexpected corruption coverage {rejected}")
    print(f"Corruptions rejected {sum(rejected.values())}/{len(seen)}")
    print(" ".join(f"{kind}={count}" for kind, count in rejected.items()))


if __name__ == "__main__":
    main()
