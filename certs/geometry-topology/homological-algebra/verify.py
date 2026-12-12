"""Construct or verify the fixed proof bank, including cross-record claims."""

import argparse
from collections import Counter
from copy import deepcopy
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

from src import contrasts, experiments, geometry, integral, native, persistence, stability

DEFAULT = ROOT / "data" / "certificates.jsonl"


def _unique(pairs):
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError("duplicate object key")
    return obj


def _invalid_number(value):
    raise ValueError(f"non-integer JSON number {value}")


def _check_types(x):
    if type(x) is list:
        for y in x:
            _check_types(y)
    elif type(x) is dict:
        for y in x.values():
            _check_types(y)
    elif x is not None and type(x) not in (str, int):
        raise ValueError("expected an exact integer, string or null")


def read(path):
    records = {}
    with path.open(encoding="utf-8") as stream:
        for line_number, line in enumerate(stream, 1):
            row = json.loads(line, object_pairs_hook=_unique, parse_float=_invalid_number,
                             parse_constant=_invalid_number)
            if type(row) is not dict or set(row) != {"id", "input", "proof"}:
                raise ValueError(f"invalid record at line {line_number}")
            key = row["id"]
            if type(key) is not str or key in records:
                raise ValueError(f"invalid or repeated id at line {line_number}")
            records[key] = row
    return records


def _cells(cells):
    return [[c.name, c.degree, str(c.time), [[name, str(x)] for name, x in c.faces]]
            for c in cells]


def _native_f2(cells, proof):
    def bits(matrix):
        return [sum(1 << i for i in column) for column in matrix]

    d = bits(persistence.boundary(cells, "F2"))
    v = bits(persistence.decode(proof["V"], len(cells), "F2"))
    r = bits(persistence.decode(proof["R"], len(cells), "F2"))
    degrees = [c.degree for c in cells]
    native.verify_native(d, degrees, v, r, proof["low"])
    reference = persistence.reduce_bits(d)
    for isa in native.available():
        reduced, low = native.reduce_native(d, degrees, isa)
        bars = [(bar[1], bar[2]) for bar in proof["bars"]]
        if reduced != reference or low != proof["low"] or native.pair_indices(low) != bars:
            raise ValueError(f"native {isa} disagrees with integer oracle")


class Catalog:
    """Bind each proof to an explicit input, never trusting labels from disk."""

    def __init__(self):
        self.chains = integral.examples()
        for p in experiments.POWERS:
            self.chains[f"large{p}"] = experiments.ill_conditioned(p)
        self.filtrations = experiments.filtrations()
        self.inputs = {}
        for name, (ranks, ds) in self.chains.items():
            self.inputs[f"integral.{name}"] = {"ranks": ranks, "boundaries": ds}
        for name in ("torus", "wedge", "retraction", "dunce"):
            self.inputs[f"geometry.{name}"] = name
        for field in experiments.FIELDS:
            for name, cells in self.filtrations.items():
                self.inputs[f"persistence.{name}.{field}"] = _cells(cells)
            for name in experiments.STABILITY:
                self.inputs[f"stability.{name}.{field}"] = [
                    f"persistence.{name}.{field}", f"persistence.{name}_changed.{field}"]
        for p in experiments.POWERS:
            self.inputs[f"contrast.{p}"] = [f"integral.large{p}", f"persistence.large{p}.Q"]

    def _arguments(self, key, records):
        kind, name, *rest = key.split(".")
        if kind == "integral":
            return self.chains[name]
        if kind == "geometry":
            return (name,)
        if kind == "persistence":
            return self.filtrations[name], rest[0]
        a, b = (records[k]["proof"] for k in self.inputs[key])
        if kind == "stability":
            return self.filtrations[name], self.filtrations[name + "_changed"], a["bars"], b["bars"]
        return int(name), a, b

    def generate(self):
        records = {}
        geometric = geometry.examples()
        for key, source in self.inputs.items():
            kind, name, *_ = key.split(".")
            args = self._arguments(key, records)
            if kind == "geometry":
                proof = geometric[name]
            elif kind == "contrast":
                proof = contrasts.observe(int(name))
            else:
                module = {"integral": integral, "persistence": persistence, "stability": stability}
                proof = module[kind].certify(*args)
            records[key] = {"id": key, "input": deepcopy(source), "proof": proof}
        return records

    def check_one(self, key, record, verified, *, use_native=False):
        _check_types(record)
        if (type(record) is not dict or set(record) != {"id", "input", "proof"}
                or record["id"] != key or record["input"] != self.inputs[key]):
            raise ValueError("record input or schema mismatch")
        proof = record["proof"]
        args = self._arguments(key, verified)
        kind = key.split(".")[0]
        if kind == "contrast":
            power, chain, filtration = args
            contrasts.verify(power, proof, chain, filtration)
        else:
            module = {"integral": integral, "geometry": geometry,
                      "persistence": persistence, "stability": stability}
            module[kind].verify(*args, proof)
        if use_native and kind == "persistence" and args[1] == "F2":
            _native_f2(args[0], proof)
        if use_native and kind == "integral":
            from src import product
            product.verify(*args, proof)

    def check(self, records, *, use_native=True):
        if records.keys() != self.inputs.keys():
            raise ValueError(f"record set mismatch {sorted(records.keys() ^ self.inputs.keys())}")
        verified = {}
        for key in self.inputs:
            try:
                self.check_one(key, records[key], verified, use_native=use_native)
            except ValueError as exc:
                raise ValueError(f"{key} failed verification ({exc})") from exc
            verified[key] = records[key]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--write", action="store_true", help="rebuild the bundled JSON lines")
    group.add_argument("--file", type=Path, default=DEFAULT, help="verify another copy")
    args = parser.parse_args()
    catalog = Catalog()
    if args.write:
        records = catalog.generate()
        catalog.check(records, use_native=False)
        lines = [json.dumps(row, sort_keys=True, separators=(",", ":")) for row in records.values()]
        DEFAULT.write_text("\n".join(lines) + "\n", encoding="utf-8")
    else:
        records = read(args.file)
        catalog.check(records)
        print("Checked native paths", ", ".join(native.available()))
    counts = Counter(k.split(".")[0] for k in records)
    print(f"{len(records)} records verified", dict(counts))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError) as error:
        sys.exit(f"Verification failed. {error}")
