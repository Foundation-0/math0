"""Generate or verify a complete JSON Lines certificate bundle."""

import argparse
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
DATA = ROOT / "data" / "certificates.jsonl"
sys.path.insert(0, str(ROOT / "src"))

import cyclotomic
import forms
import pell

DOMAINS = {
    "class_group": (forms.DISCRIMINANTS, forms.verify),
    "factorization": ((-20,), forms.verify),
    "pell": (pell.RADICANDS, pell.verify),
    "cyclotomic": (range(1, 106), cyclotomic.verify),
    "bernoulli": (range(0, 61, 2), cyclotomic.verify),
    "kummer": (cyclotomic.ODD_PRIMES, cyclotomic.verify),
}
EXPECTED = tuple((kind, i) for kind, (indices, _) in DOMAINS.items() for i in indices)
MAX_LINE = 65536


def records():
    yield from forms.records()
    yield from pell.records()
    yield from cyclotomic.records()


def _object(pairs):
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError("duplicate JSON key")
    return obj


def _invalid_number(token):
    raise ValueError("fractional or nonfinite number")


def _validate(value, level=0):
    if level > 12:
        raise ValueError("excessive nesting")
    if type(value) is dict:
        for key, item in value.items():
            if type(key) is not str:
                raise ValueError("expected string key")
            _validate(item, level + 1)
    elif type(value) is list:
        for item in value:
            _validate(item, level + 1)
    elif type(value) is int:
        if value.bit_length() > 256:
            raise ValueError("integer outside certificate domain")
    elif type(value) is not str:
        raise ValueError("expected integer, string, array or object")


def verify(record):
    """Validate a single object and return its domain key."""
    try:
        _validate(record)
        kind = record["kind"]
        index = record["d" if kind in ("class_group", "factorization", "pell") else "n"]
        indices, check = DOMAINS[kind]
        if type(index) is not int or index not in indices:
            raise ValueError("unexpected certificate index")
        check(record)
        return kind, index
    except (KeyError, IndexError, TypeError, AttributeError, RecursionError) as error:
        raise ValueError("malformed certificate") from error


def decode(line):
    """Decode one bounded UTF-8 record. No ignored keys or rounded numbers."""
    if len(line) > MAX_LINE:
        raise ValueError("oversized record")
    try:
        record = json.loads(line.decode("utf-8"), object_pairs_hook=_object,
                            parse_constant=_invalid_number, parse_float=_invalid_number)
        verify(record)
        return record
    except RecursionError as error:
        raise ValueError("excessive JSON nesting") from error


def read_bundle(stream):
    bundle = []
    for position, expected in enumerate(EXPECTED, start=1):
        line = stream.readline(MAX_LINE + 1)
        if not line:
            raise ValueError(f"missing record {position}")
        try:
            record = decode(line)
            if (record["kind"], record.get("d", record.get("n"))) != expected:
                raise ValueError(f"expected {expected}")
        except ValueError as error:
            raise ValueError(f"record {position}: {error}") from error
        bundle.append(record)
    if stream.read(1):
        raise ValueError("extra data after last record")
    return bundle


def load(path=DATA):
    with path.open("rb") as stream:
        return read_bundle(stream)


def encode(record):
    return (json.dumps(record, sort_keys=True, separators=(",", ":"),
                       allow_nan=False) + "\n").encode("ascii")


def generate():
    bundle = list(records())
    if tuple(map(verify, bundle)) != EXPECTED:
        raise ValueError("generator returned incomplete bundle")
    return b"".join(map(encode, bundle))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", nargs="?", default="verify",
                        choices=("verify", "generate", "replay"))
    parser.add_argument("--file", type=Path, default=DATA, help="input bundle")
    args = parser.parse_args()
    if args.action == "generate":
        sys.stdout.buffer.write(generate())
        return
    try:
        bundle = load(args.file)
        if args.action == "replay" and args.file.read_bytes() != generate():
            raise ValueError("bundle differs from deterministic regeneration")
    except (ValueError, OSError) as error:
        parser.error(str(error))
    print(f"{len(bundle)} certificates verified")
    for kind, (indices, _) in DOMAINS.items():
        print(f"{kind:16} {len(indices):3}")


if __name__ == "__main__":
    main()
