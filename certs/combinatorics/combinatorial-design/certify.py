"""Generate or replay the complete catalog, with optional native cross-checks."""

import argparse
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
if __name__ == "__main__":
    sys.path.insert(0, str(ROOT))

from src import designs, graphs, matrices, native


DATA = ROOT / "data" / "certificates.jsonl"
MODULES = (matrices, designs, graphs)
VERIFIERS = {
    **dict.fromkeys(("hadamard", "conference", "divisibility"), matrices.verify),
    **dict.fromkeys(("design", "brc", "fisher"), designs.verify),
    **dict.fromkeys(("srg", "srg_obstruction", "nonisomorphic"), graphs.verify),
}


def encode(record):
    return json.dumps(record, allow_nan=False, sort_keys=True, separators=(",", ":"))


def _unique(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError("duplicate field")
        result[key] = value
    return result


def _reject(token):
    raise ValueError(f"non-integer number {token!r}")


def decode(line):
    """Read one bounded JSON record. Reject ambiguous keys and scalar types."""
    if len(line) > 65536:
        raise ValueError("oversized record")
    try:
        result = json.loads(line, object_pairs_hook=_unique, parse_float=_reject,
                            parse_constant=_reject)
    except RecursionError as exc:
        raise ValueError("excessive nesting") from exc
    if type(result) is not dict or type(result.get("kind")) is not str:
        raise ValueError("missing kind")
    if type(result.get("name")) is not str or not result["name"]:
        raise ValueError("missing name")
    pending = [(result, 0)]
    while pending:
        value, depth = pending.pop()
        if depth > 12:
            raise ValueError("excessive nesting")
        if type(value) is dict:
            pending.extend((v, depth + 1) for v in value.values())
        elif type(value) is list:
            pending.extend((v, depth + 1) for v in value)
        elif type(value) is int:
            if value.bit_length() > 256:
                raise ValueError("oversized integer")
        elif type(value) is not str:
            raise ValueError("expected only integers and strings as leaves")
    return result


def verify_line(line):
    record = decode(line)
    verify = VERIFIERS.get(record["kind"])
    if verify is None:
        raise ValueError("unknown certificate kind")
    try:
        verify(record)
    except (IndexError, KeyError, TypeError, ZeroDivisionError) as exc:
        raise ValueError("invalid certificate structure") from exc
    return record


def generate():
    return [r for module in MODULES for r in module.records()]


def read_catalog(path=DATA):
    """Check the mathematics before checking the catalog order and completeness."""
    expected = generate()
    result = []
    with path.open("rb") as source:
        for i, original in enumerate(expected, 1):
            try:
                record = verify_line(source.readline(65537).decode("utf-8"))
                if record != original:
                    raise ValueError(f"expected canonical {original['name']}")
            except ValueError as exc:
                raise ValueError(f"record {i} failed: {exc}") from exc
            result.append(record)
        if source.read(1):
            raise ValueError("unexpected additional records")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate the bundled catalog")
    parser.add_argument("--roundoff", action="store_true", help="show binary64 determinant errors")
    parser.add_argument("--native", action="store_true", help="also check the compiled C kernels")
    parser.add_argument("--input", type=Path, help="check another copy of the complete catalog")
    args = parser.parse_args()
    if args.write:
        if args.input:
            parser.error("--write and --input are mutually exclusive")
        data = "".join(encode(r) + "\n" for r in generate())
        for line in data.splitlines():
            verify_line(line)
        DATA.write_bytes(data.encode("ascii"))
    try:
        records = read_catalog(args.input or DATA)
        print(f"verified {len(records)} exact certificates")
        if args.roundoff:
            from src.roundoff import comparison
            for record in records:
                if record["kind"] == "hadamard" and record["order"] in (28, 36):
                    cast, lu = comparison(record)
                    print(f"{record['name']} | binary64 cast error {cast:+d}, "
                          f"elimination error {lu:+d}")
        if args.native:
            native.ensure_build()
            lib = native.library()
            sizes = native.cross_check(records, lib)
            paths = ", ".join(native.ISAS[i] for i in native.available(lib))
            print(f"{paths} | {sizes[0]} matrices, {sizes[1]} vectors, "
                  f"{sizes[2]} int64 outputs per path | 0 differing bits")
    except (ValueError, OSError, RuntimeError) as exc:
        parser.exit(1, f"verification failed: {exc}\n")


if __name__ == "__main__":
    main()
