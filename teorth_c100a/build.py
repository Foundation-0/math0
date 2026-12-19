"""Rebuild the self-contained certificate from the pinned predecessor."""
import gzip
import hashlib
import json
import sys
from collections import Counter
from fractions import Fraction
from pathlib import Path

SOURCE = "22feb692fdc24b2d9e5570b1d24b934939b0a669f8c38c72fd7198dcf031e695"
RESULT = "2bca2d3f1a31e843f0bcc3a73d41f46b14d54944222c9d8b2fc99d7ae739f344"


def build(path):
    raw = Path(path).read_bytes()
    if hashlib.sha256(raw).hexdigest() != SOURCE:
        raise ValueError("wrong source digest")
    cert = json.loads(gzip.decompress(raw))
    patch = json.loads(Path(__file__).with_name("patch.json").read_bytes())
    changes = Counter()
    for probe, edits in zip(cert["probes"], patch.pop("delta"), strict=True):
        pairs = {(i, j): w for i, j, w in probe["pairs"]}
        coords = probe["coords"]
        for i, j, w in edits:
            if i == j:
                probe["sing"][i] += w
            else:
                pairs[i, j] = pairs.get((i, j), 0) + w
            a, b, c, d = (x-y for x, y in zip(coords[i], coords[j]))
            changes[a*a+33*b*b+3*c*c+99*d*d, 2*a*b+6*c*d] += w
        probe["pairs"] = [[i, j, w] for (i, j), w in sorted(pairs.items()) if w]
    if changes != Counter({(1296, 0): 61899000}):
        raise ValueError("unexpected finite perturbation")
    cert["transfers"].extend(patch.pop("extra_transfers"))
    patch.pop("cuts")
    cert.update(patch)
    return cert


def compare(c):
    q = Fraction(c["bound_num"], c["bound_den"])
    t = c["exact_totals"]
    a, b, r = t["G"]-t["A"], t["K"]+t["A"], t["B"]
    u = q-Fraction(1, c["bound_den"])
    if not (a > 0 and b > 0 and 0 < u < q < 1 and a*u*u+b*u <= r < a*q*q+b*q):
        raise ValueError("not a tight upward rounding")
    if not (q < Fraction(51089706654, 93483544013)
            and 1027*q*q+93483542986*q < 51089706654):
        raise ValueError("comparison with previous root failed")
    print("Strict improvement, cleared numerator",
          a*c["bound_num"]**2+b*c["bound_num"]*c["bound_den"]-r*c["bound_den"]**2)


if __name__ == "__main__":
    result = build(sys.argv[1])
    compare(result)
    data = json.dumps(result, sort_keys=True, separators=(",", ":")).encode()
    if hashlib.sha256(data).hexdigest() != RESULT:
        raise ValueError("wrong result digest")
    Path(sys.argv[2]).write_bytes(gzip.compress(data, mtime=0))
    print("Expanded JSON SHA-256", RESULT)
