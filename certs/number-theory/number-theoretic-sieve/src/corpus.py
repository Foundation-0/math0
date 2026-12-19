"""Bounded, canonical JSON Lines with a separate mathematical check per row."""

from collections import Counter
import json
from pathlib import Path

if __name__ == "__main__":
    import sys
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from src import arithmetic, oracle, proofs

DATA = Path(__file__).resolve().parents[1] / "data" / "certificates.jsonl"
MAX_ROW = 65536
ARITHMETIC = ("dirichlet", "cyclotomic", "cyclotomic_block")


def _sieve_record(n):
    t = oracle.sieve(n)
    return dict(kind="sieve", n=n, pi=t.pi, mertens=t.mertens, summatory=t.summatory)


def _mr_record(n):
    return dict(kind="miller_rabin", n=n, prime=proofs.is_prime64(n, 7))


def records():
    yield from arithmetic.records()
    yield from proofs.records()
    for n in oracle.CHECKPOINTS:
        yield _sieve_record(n)
    for n in oracle.CHALLENGES:
        yield _mr_record(n)


def encode(row):
    return (json.dumps(row, sort_keys=True, separators=(",", ":"), allow_nan=False)
            + "\n").encode("ascii")


def verify(row):
    if type(row) is not dict or type(row.get("kind")) is not str or type(row.get("n")) is not int:
        raise ValueError("expected a typed record with an integer n")
    kind, n = row["kind"], row["n"]
    if kind in ARITHMETIC:
        arithmetic.verify(row)
    elif kind == "sieve":
        if n not in oracle.CHECKPOINTS or encode(row) != encode(_sieve_record(n)):
            raise ValueError("invalid sieve checkpoint")
    elif kind == "miller_rabin":
        if n not in oracle.CHALLENGES or encode(row) != encode(_mr_record(n)):
            raise ValueError("invalid Miller-Rabin challenge")
        if proofs.is_prime64(n, 12) != row["prime"]:
            raise ValueError("base sets disagree")
    else:
        proofs.verify(row)


def _no_float(token):
    raise ValueError("floating-point fields are forbidden")


def _integer(token):
    if len(token) > 40:
        raise ValueError("integer exceeds record width")
    return int(token)


def parse(line):
    if len(line) > MAX_ROW:
        raise ValueError("record too large")
    try:
        row = json.loads(line.decode("ascii"), parse_float=_no_float,
                         parse_constant=_no_float, parse_int=_integer)
        if encode(row) != line:
            raise ValueError("noncanonical record")
        verify(row)
        return row
    except RecursionError as exc:
        raise ValueError("record nested too deeply") from exc


def check(stream, expected):
    """Enforce the full ordered corpus even if all supplied rows are valid."""
    counts = Counter()
    for number, reference in enumerate(expected, start=1):
        line = stream.readline(MAX_ROW + 1)
        try:
            row = parse(line)
            if line != encode(reference):
                raise ValueError("unexpected record")
        except ValueError as exc:
            raise ValueError(f"line {number}: {exc}") from exc
        counts[row["kind"]] += 1
    if stream.read(1):
        raise ValueError("trailing data")
    return counts


if __name__ == "__main__":
    with DATA.open("rb") as source:
        print("Verified", sum(check(source, records()).values()), "records")
