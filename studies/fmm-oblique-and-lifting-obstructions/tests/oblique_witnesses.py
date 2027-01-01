"""Extract one even-denominator coefficient per source decomposition."""
import csv
import gzip
import hashlib
import json
import math
from fractions import Fraction
from pathlib import Path
import sys

COLS = "path sha256 rank term i j k u v w numerator denominator".split()


def valuation(z):
    # v2 for a nonzero rational in lowest terms.
    n,d = z.numerator, z.denominator
    return (n & -n).bit_length() - (d & -d).bit_length()


def witness(path):
    data = path.read_bytes()
    obj = json.loads(gzip.decompress(data))
    for r, triple in enumerate(zip(*(obj[s+"_sparse"] for s in "uvw"), strict=True)):
        hits = [min(((i,Fraction(c)) for i,c in y if c),
                    key=lambda p: valuation(p[1])) for y in triple]
        inds,vals = zip(*hits)
        z = math.prod(vals)
        if z.denominator % 2 == 0:
            return [path.parent.name+"/"+path.name,hashlib.sha256(data).hexdigest(),
                    obj["rank"],r,*inds,*vals,z.numerator,z.denominator]
    raise ValueError(f"no witness in {path}")


def check(file):
    seen = set()
    archived = witness(next(Path("seeds/oblique").glob("*.json.gz")))
    archived[0] = "schemes_classic_le16/" + Path(archived[0]).name
    linked = False
    with file.open() as f:
        for entry in csv.DictReader(f):
            z = math.prod(Fraction(entry[s]) for s in "uvw")
            if (z.numerator != int(entry["numerator"]) or
                z.denominator != int(entry["denominator"]) or
                z.numerator % 2 != 1 or z.denominator % 2 != 0):
                raise ValueError(f"bad witness: {entry}")
            seen.add(entry["sha256"])
            if entry["path"] == archived[0]:
                require_match = [entry[field] for field in COLS] == list(map(str,archived))
                if not require_match:
                    raise ValueError("inconsistent bundled factor")
                linked = True
    if len(seen) != 58 or not linked:
        raise ValueError("incomplete set of source hashes")
    print("58 distinct source hashes with odd numerator and even denominator")


if __name__ == "__main__":
    if len(sys.argv) > 1:
        writer = csv.writer(sys.stdout, lineterminator="\n")
        writer.writerow(COLS)
        for path in sorted(Path(sys.argv[1]).glob("schemes_*/*.json.gz")):
            writer.writerow(witness(path))
            sys.stdout.flush()
    else:
        check(Path("results/oblique_witnesses.csv"))
