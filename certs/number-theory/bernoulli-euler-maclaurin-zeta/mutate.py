"""Inject one defect at a time, after the digest checks, into a valid run."""

from copy import deepcopy
from math import comb, factorial
from pathlib import Path
import sys
from unittest.mock import patch

sys.path.append(str(Path(__file__).resolve().parent))
from proofs import produce, replay, storage
import verify


def arithmetic_mutants(b):
    """Rerun actual producer code with individual arithmetic substitutions."""
    # Lose the constant term when solving the last recurrence.
    with patch.object(produce, "comb", lambda n, k: 0 if (n, k) == (61, 0) else comb(n, k)):
        broken = produce.binomial()
    yield "bernoulli", "missing constant", list(map(str, broken))

    # Use the recurrence sign for the linear Bernoulli term.
    with patch.object(produce, "comb", lambda n, k: -n if k == 1 else comb(n, k)):
        sums = produce.faulhaber(b)
    yield "faulhaber", "negative first Bernoulli term", sums

    with patch.object(produce, "factorial", lambda n: factorial(n - 1)):
        ratios = produce.zeta(b)
    yield "zeta", "factorial off by one", ratios


def certificate_mutants(data):
    edits = [
        ("bernoulli", (0,), "0"),
        ("bernoulli", (1,), "1/2"),
        ("bernoulli", (2,), "2/12"),
        ("bernoulli", (32,), "7709321041217/510"),
        ("bernoulli", (59,), "1"),
        ("clausen", (0, "primes"), [2, 3, 3]),
        ("clausen", (1, "denominator"), 60),
        ("clausen", (29, "lifted"), 0),
        ("clausen", (29, "primes", -1), 59),
        ("kummer", (0, "pairs"), {}),
        ("kummer", (-1, "pairs"), ""),
        ("kummer", (1, "pairs", 0, 2), 0),
        ("kummer", (1, "pairs", 0, 1), 4),
        ("kummer", (1, "pairs", -1, 2), 5),
        ("kummer", (10, "irregular", 0, 1), 208360028141),
        ("kummer", (15, "irregular"), []),
        ("faulhaber", ("points", 1), True),
        ("faulhaber", ("polynomials", 0, "sums", 0), 1),
        ("faulhaber", ("polynomials", 1, "coefficients", 1), "-1/2"),
        ("faulhaber", ("polynomials", 20, "sums", -1), 1024**20),
        ("zeta", ("even", 0), "1/3"),
        ("zeta", ("even", -1), "0"),
        ("zeta", ("nonpositive", 0), "1/2"),
        ("zeta", ("nonpositive", 58), "1"),
        ("zeta", ("nonpositive", 59), "0"),
        ("euler", ("polynomial", 0, "coefficients", 0), "1"),
        ("euler", ("polynomial", 10, "order"), 5),
        ("euler", ("polynomial", 59, "coefficients", 2), "0"),
        ("euler", ("harmonic", 0, "optimum"), 3),
        ("euler", ("harmonic", 4, "remainders", 30), "0"),
        ("cancellation", (0, "exact"), "1/3"),
        ("cancellation", (1, "condition"), "1"),
        ("cancellation", (12, "bits"), "0x7081b3c0"),
        ("cancellation", (12, "rounded"), "0"),
        ("cancellation", (-1, "relative_error"), "1"),
        ("cancellation", (-1, "sign_flip"), False),
    ]
    for key, path, replacement in edits:
        changed = deepcopy(data[key])
        parent = changed
        for step in path[:-1]:
            parent = parent[step]
        parent[path[-1]] = replacement
        yield key, str(path), changed
    for key, block in data.items():
        changed = deepcopy(block)
        if isinstance(block, list):
            changed.pop()
        else:
            changed.pop(next(iter(changed)))
        yield key, "incomplete coverage", changed


def main():
    data = verify.read()
    b = verify.verify(data)
    killed = 0
    cases = [*arithmetic_mutants(b), *certificate_mutants(data)]
    for key, detail, mutant in cases:
        if storage.encode(mutant) == storage.encode(data[key]):
            raise RuntimeError(f"ineffective mutation in {key} at {detail}")
        try:
            verify.exact_types(mutant)
            if key == "bernoulli":
                replay.bernoulli(mutant)
            else:
                verify.CHECKS[key](mutant, b)
        except ValueError:
            killed += 1
        else:
            raise RuntimeError(f"surviving mutation in {key} at {detail}")
    bad_json = (b'{"x": 0, "x": 1}\n', b'1.0\n', b'NaN\n', b'1 \n')
    for raw in bad_json:
        try:
            storage.decode(raw)
        except ValueError:
            killed += 1
        else:
            raise RuntimeError(f"accepted invalid JSON {raw!r}")
    print(f"Python mutations killed: {killed}/{len(cases) + len(bad_json)}")


if __name__ == "__main__":
    main()
