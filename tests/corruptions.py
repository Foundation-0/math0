"""Alter individual public claims, then submit them to the ordinary reader."""

from collections import Counter
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from delaunay_cert.records import PREDICATES, encode, load, number, parse


def forgeries(item):
    kind = item["kind"]
    if kind in PREDICATES:
        det = number(item["det"])
        yield dict(item, det=encode(2*det if det else 1))
        yield dict(item, sign=-item["sign"] or 1)
    elif kind == "mesh":
        proof = item["proof"]
        for key in ("vertices", "edges", "faces", "local", "local_ties", "global", "global_ties"):
            yield dict(item, proof={**proof, key: proof[key] + 1})
        for k in range(3):
            circle, *others = proof["circles"]
            changed = circle.copy()
            changed[k] = encode(number(changed[k]) + 1)
            yield dict(item, proof=dict(proof, circles=[changed, *others]))
        first, *rest = item["final"]
        yield dict(item, final=[first[::-1], *rest])
        yield dict(item, initial=item["initial"][1:])
        if item["flips"]:
            step, *tail = item["flips"]
            yield dict(item, flips=[dict(step, after=step["before"]), *tail])
            yield dict(item, flips=[dict(step, insert=step["remove"]), *tail])
            yield dict(item, flips=tail)
    elif kind == "pick":
        c = item["counts"]
        for key in c:
            yield dict(item, counts={**c, key: c[key] + 1})
        # This forgery still satisfies the identity.
        yield dict(item, counts=dict(c, area2=c["area2"] + 2, interior=c["interior"] + 1))
    elif kind == "hull":
        ring = item["cycle"]
        yield dict(item, cycle=ring[1:])
        yield dict(item, cycle=ring[::-1])
        yield dict(item, cycle=[*ring, ring[0]])
    elif kind == "drift":
        for field in ("exact", "rounded"):
            for order, value in item[field].items():
                yield {**item, field: {**item[field], order: value + 1}}


def malformed():
    valid = '{"kind":"orient2d","points":[[0,0],[1,0],[0,1]],"det":1,"sign":1}'
    parse(valid)
    yield valid.encode("utf-16")
    yield valid.encode("utf-8-sig")
    yield valid.replace('"det":1', '"det":2,"det":1')
    yield valid[:-1]
    yield valid + valid
    yield valid + " " * 262144
    yield "[" * 2000 + "]" * 2000
    for bad in ('true', 'null', 'NaN', 'Infinity', '1.0', '1e0', '"2/2"', '"-1/-1"',
                '"1/1"', '"1/0"', '"01/2"', '1' * 513, '"1/' + '2'*513 + '"'):
        yield valid.replace('"det":1', '"det":' + bad)
    yield valid.replace('[0,0]', '[-0,0]')
    yield valid.replace('"sign":1', '"sign":true')
    yield valid.replace('"kind":', '"extra":0,"kind":')
    yield valid.replace('orient2d', 'incircle')
    yield valid.replace('[0,0]', '[true,0]')


def main():
    seen = set()
    rejected = Counter()

    def check(kind, line):
        if line in seen:
            raise RuntimeError("non-distinct test case")
        seen.add(line)
        try:
            parse(line)
        except ValueError:
            rejected[kind] += 1
        else:
            raise RuntimeError(f"accepted corrupted {kind} record")

    for item in load(ROOT / "data" / "certificates.jsonl"):
        for bad in forgeries(item):
            check(item["kind"], json.dumps(bad, sort_keys=True, separators=(",", ":")))
    for line in malformed():
        check("format", line)
    if len(seen) < 500 or sum(rejected.values()) != len(seen):
        raise RuntimeError("corruption test count mismatch")
    print("Corruptions", dict(sorted(rejected.items())))
    print(f"Rejected {sum(rejected.values())}/{len(seen)} distinct corruptions")


if __name__ == "__main__":
    main()
