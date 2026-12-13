"""Rebuild and verify the ordered certificate corpus, with a strict wire format."""

import argparse
import hashlib
import json
import sys
from functools import lru_cache
from itertools import zip_longest
from math import comb
from pathlib import Path

HERE = Path(__file__).resolve().parent
if __package__:
    from . import binary
    from .field import MUL, field_records, prime_record, require
    from .rs import ReedSolomon, add, locator, multiply, scale, valid_key
else:
    if __name__ == "__main__":
        sys.path.insert(0, str(HERE))
    import binary
    from field import MUL, field_records, prime_record, require
    from rs import ReedSolomon, add, locator, multiply, scale, valid_key

CORPUS = HERE.parent / "data" / "certificates.jsonl"
PROFILES = ((8, 4), (10, 5), (11, 5), (15, 9), (31, 23), (255, 223))
MAX_LINE = 65536


@lru_cache(maxsize=len(PROFILES))
def profile(n, k):
    return ReedSolomon(n, k)


def trace(code, e, nu):
    """One reproducible trial for each admissible pair of erasure/error counts."""
    n, k = code.n, code.k
    name = f"decode_{n}_{k}_{e}_{nu}"
    stream = hashlib.shake_256(name.encode("ascii")).digest(k + 5*n)
    sent = code.encode(stream[:k])
    # Rank coordinates by separate four-byte keys, with ties in index order.
    order = sorted(range(n), key=lambda i: stream[k + 4*i:k + 4*i + 4])
    erasures = sorted(order[:e])
    received = sent.copy()
    for i in order[:e + nu]:
        received[i] ^= stream[k + 4*n + i] or 1
    answer = code.decode(received, erasures)
    require(list(answer.word) == sent, "bounded-distance recovery")
    return {"id": name, "n": n, "k": k, "erasures": erasures, "unknown": nu,
            "received": received, **{key: list(value) for key, value in vars(answer).items()}}


def check_trace(item, code):
    """Check support, values and both key polynomials from the claimed correction.

    This path forms the numerator as a sum of partial fractions with the
    common denominator cleared. It never calls either recurrence solver.
    """
    n, k = code.n, code.k
    require((item["n"], item["k"]) == (n, k), "dimension mismatch")
    w, y, e = item["word"], item["received"], item["erasures"]
    require(code.encode(w[:k]) == w, "decoded word is outside the code")
    s = code.syndromes(y)
    require(s == item["syndrome"], "syndrome mismatch")
    require(e == sorted(set(e)) and all(type(i) is int and 0 <= i < n for i in e),
            "invalid erasures")
    errors = [i for i in range(n) if y[i] != w[i] and i not in e]
    require(len(errors) == item["unknown"] and 2*len(errors) + len(e) <= code.r,
            "decoding radius")
    positions = sorted(e + errors)
    values = [y[i] ^ w[i] for i in positions]
    require(positions == item["positions"] and values == item["magnitudes"], "errata")
    unknown = locator(code.x[i] for i in errors)
    require(unknown == item["bm"] == item["euclid"], "solver mismatch")
    lam = locator(code.x[i] for i in positions)
    require(lam == item["locator"], "full locator")
    omega = []
    # Synthetic division by 1 + X_i z cancels each pole in turn.
    for i, value in zip(positions, values):
        quotient = [1]
        for coefficient in lam[1:-1]:
            quotient.append(coefficient ^ MUL[code.x[i]][quotient[-1]])
        require(multiply(quotient, [1, code.x[i]]) == lam, "uncancelled pole")
        omega = add(omega, scale(quotient, MUL[code.weights[i]][value]))
    require(omega == item["evaluator"] and valid_key(s, lam, omega), "key equation")


def obstructions():
    code = profile(8, 4)
    target = list(code.g[0])
    t = code.r // 2
    received = [0] * code.n
    for j in [i for i, x in enumerate(target) if x][:t + 1]:
        received[j] = target[j]
    answer = code.decode(received)
    residual = code.syndromes(answer.word)
    require(sum(bool(x) for x in received) == t + 1 and list(answer.word) == target
            and sum(a != b for a, b in zip(received, target)) == t and not any(residual),
            "missing miscorrection")
    yield {"id": "rs_miscorrection", "n": code.n, "k": code.k, "t": t,
           "sent": [0]*code.n, "received": received, "decoded": target, "residual": residual}
    forged_d = 6
    require(forged_d > code.r + 1 == sum(x != 0 for x in target), "Singleton witness")
    yield {"id": "singleton_forgery", "n": code.n, "k": code.k,
           "claimed_distance": forged_d, "counterexample": target}
    n, k, d = 7, 5, 3
    required = (1 << k) * sum(comb(n, j) for j in range((d - 1)//2 + 1))
    require(required > 1 << n, "packing violation")
    yield {"id": "packing_forgery", "n": n, "k": k, "claimed_distance": d,
           "required": required, "space": 1 << n}

    lam, omega, s = list(answer.locator), list(answer.evaluator), list(answer.syndrome)
    require(valid_key(s, lam, omega), "baseline key")
    for label in ("locator", "evaluator"):
        a, b = lam.copy(), omega.copy()
        if label == "locator":
            a[1] ^= 1
        else:
            b[0] ^= 1
        require(a[-1] and b[-1] and not valid_key(s, a, b), "forged key accepted")
        yield {"id": f"forged_{label}", "syndrome": s, "locator": lam, "evaluator": omega,
               "bad_locator": a, "bad_evaluator": b}


def records():
    yield from field_records()
    yield prime_record()
    yield from binary.records()
    for n, k in PROFILES:
        code = profile(n, k)
        yield code.certificate()
        for e in range(code.r + 1):
            for nu in range((code.r - e)//2 + 1):
                yield trace(code, e, nu)
    yield from obstructions()


def canonical(item):
    return (json.dumps(item, sort_keys=True, separators=(",", ":"), allow_nan=False)
            + "\n").encode("ascii")


def verify_line(line, expected):
    """Limit input size and accept exactly one canonical JSON encoding per claim."""
    require(type(line) is bytes and 0 < len(line) <= MAX_LINE, "record size")
    try:
        item = json.loads(line.decode("ascii"))
        require(type(item) is dict and item.keys() == expected.keys(), "record shape")
        require(canonical(item) == line, "noncanonical record")
        if expected["id"].startswith("decode_"):
            check_trace(item, profile(expected["n"], expected["k"]))
        # Byte comparison distinguishes booleans, floats and integers. It also
        # binds every claim to its designated test vector and corpus position.
        require(line == canonical(expected), "record differs from recomputation")
    except (ValueError, TypeError, KeyError, IndexError, RecursionError, OverflowError) as exc:
        raise ValueError(f"{expected['id']}: invalid certificate ({exc})") from exc


def verify_stream(stream, reference):
    count = 0
    for line, expected in zip_longest(iter(lambda: stream.readline(MAX_LINE + 1), b""), reference):
        require(line is not None and expected is not None, "missing or extra record")
        verify_line(line, expected)
        count += 1
    return count


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("path", type=Path, nargs="?", default=CORPUS)
    cli.add_argument("--emit", action="store_true", help="write the derived corpus to stdout")
    args = cli.parse_args()
    if args.emit:
        for item in records():
            sys.stdout.buffer.write(canonical(item))
    else:
        try:
            with args.path.open("rb") as stream:
                count = verify_stream(stream, records())
        except (OSError, ValueError) as exc:
            cli.exit(1, f"verification failed: {exc}\n")
        print(f"verified {count} certificates")


if __name__ == "__main__":
    main()
