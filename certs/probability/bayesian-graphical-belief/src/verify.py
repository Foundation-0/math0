"""Generate or replay the deterministic certificate corpus."""

import argparse
import json
import sys
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
DEFAULT = ROOT / "data" / "certificates.jsonl"
if __name__ == "__main__":
    sys.path.insert(0, str(ROOT / "src"))

import examples
import inference
import markov
import obstructions
import tree


def record(kind, case, proof, model=None, evidence=None):
    payload = {"kind": kind, "case": case, "proof": proof}
    if model is not None:
        payload["input"] = {
            "cards": list(model.cards.items()),
            "factors": [{"scope": f.scope, "values": f.values} for f in model.factors],
            "evidence": evidence or {},
        }
    return payload


def records():
    for name, model, evidence in examples.inference_cases():
        joint = inference.certify(model, {})
        yield record("inference", name, joint, model)
        yield record("inference", name + "-observed",
                     inference.certify(model, evidence), model, evidence)
        if name in ("chain", "branch", "collider", "parity", "alarm"):
            result = tree.certify(model)
            if (result["partition"] != joint["z"] or
                    {v: tuple(p) for v, p in result["marginals"].items()} != joint["marginals"]):
                raise ArithmeticError("tree and clique marginals disagree")
            yield record("tree", name, result, model)
        if all(x > 0 for f in model.factors for x in f.values):
            proof = markov.certify(model)
            if proof["partition"] != joint["z"]:
                raise ArithmeticError("reconstructed joint has wrong mass")
            yield record("markov", name, proof, model)
    ring, chain = examples.ring(), examples.chain()
    yield record("obstruction", "loopy", obstructions.loopy(ring), ring)
    yield record("obstruction", "broken-rip", obstructions.broken_rip(ring), ring)
    yield record("obstruction", "zero-support", markov.obstruction())
    yield record("obstruction", "non-map", tree.obstruction(chain), chain)
    yield record("obstruction", "underflow", obstructions.underflow())


def rational(value):
    if isinstance(value, Fraction):
        return str(value)
    raise TypeError(f"unexpected certificate type {type(value).__name__}")


def encode(obj):
    return (json.dumps(obj, allow_nan=False, default=rational, separators=(",", ":"),
                       sort_keys=True) + "\n").encode("ascii")


class Rejected(ValueError):
    """A record is missing, malformed, changed or out of order."""


class Replay:
    """Compute the trusted answers once, entirely from the example definitions.

    Match bytes instead of parsing an untrusted object. This rejects aliases such
    as false for 0, duplicate keys and unreduced fractions. Reads are bounded by
    the length of the next expected record, even on a stream without newlines.
    """

    def __init__(self):
        self.lines = tuple(encode(obj) for obj in records())

    def check(self, stream):
        for i, expected in enumerate(self.lines, 1):
            actual = stream.readline(len(expected) + 1)
            if actual != expected:
                offset = next((j for j, (a, b) in enumerate(zip(actual, expected)) if a != b),
                              min(len(actual), len(expected)))
                raise Rejected(f"record {i} differs at byte {offset}")
        if stream.read(1):
            raise Rejected("unexpected trailing data")
        return len(self.lines)

    def save(self, path):
        with TemporaryDirectory(dir=path.parent) as directory:
            temporary = Path(directory) / "corpus"
            temporary.write_bytes(b"".join(self.lines))
            temporary.replace(path)


def summarize(lines):
    # Parse only the trusted, recomputed records after a successful replay.
    rows = [json.loads(line) for line in lines]
    inference_rows = [row["proof"] for row in rows if row["kind"] == "inference"]
    trees = [row["proof"] for row in rows if row["kind"] == "tree"]
    graphs = [row["proof"] for row in rows if row["kind"] == "markov"]
    runs = sum(len(p["orders"]) for p in inference_rows)
    queries = sum(len(p["orders"]) * (1 + len(p["marginals"])) for p in inference_rows)
    bags = sum(len(p["cliques"]) for p in inference_rows)
    separators = sum(len(p["separators"]) for p in inference_rows)
    print(f"VE {queries} queries in {runs} order runs, {bags} cliques, {separators} separators")
    print(f"tree BP {len(trees)} trees, {sum(t['states'] for t in trees)} joint states")
    print(f"Markov {sum(p['separations'] for p in graphs)} separations, "
          f"{sum(p['identities'] for p in graphs)} conditional identities")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", type=Path, nargs="?", default=DEFAULT)
    parser.add_argument("--write", action="store_true", help="regenerate the selected corpus")
    args = parser.parse_args()
    replay = Replay()
    try:
        if args.write:
            replay.save(args.file)
        with args.file.open("rb") as stream:
            count = replay.check(stream)
    except (OSError, Rejected) as exc:
        parser.exit(1, f"rejected: {exc}\n")
    print(f"verified {count} records")
    summarize(replay.lines)


if __name__ == "__main__":
    main()
