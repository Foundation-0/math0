"""Compare committed exact inference and tree records with native enumeration."""

import json
import subprocess
import sys
from fractions import Fraction
from math import prod
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def queries(proof):
    return proof["beliefs"] + proof["separators"]


def request(record, tree):
    model = record["input"]
    cards = dict(model["cards"])
    index = {v: i for i, v in enumerate(cards)}
    evidence = model["evidence"]
    candidate = tree["proof"]["map"] if tree else evidence
    tables = queries(record["proof"])
    fields = [len(cards), len(model["factors"]), len(tables)]
    for v, card in cards.items():
        fields.extend((card, evidence.get(v, -1) + 1, candidate.get(v, 0)))
    for factor in model["factors"]:
        fields.extend((len(factor["scope"]), *(index[v] for v in factor["scope"])))
        for value in factor["values"]:
            numerator, _, denominator = value.partition("/")
            fields.extend((numerator, denominator or "1"))
    for table in tables:
        fields.extend((len(table["scope"]), *(index[v] for v in table["scope"])))
    return " ".join(map(str, fields))


def compare(record, tree, line):
    def require(ok, label):
        if not ok:
            raise ValueError(f"{record['case']}: native mismatch in {label}")

    model, proof = record["input"], record["proof"]
    cards = dict(model["cards"])
    values = iter(map(int, line.split()))
    states, scale, total, best, score = (next(values) for _ in range(5))
    require(states == prod(n for v, n in cards.items() if v not in model["evidence"]), "states")
    require(0 <= score <= best <= total and scale > 0, "mass bounds")
    z = str(Fraction(total, scale))
    require(proof["z"] == proof["quotient"] == z, "partition")
    require(proof["clique_totals"] == [z] * len(proof["beliefs"]), "clique totals")
    require(proof["separator_totals"] == [z] * len(proof["separators"]), "separator totals")

    post, maxima = {}, {}
    for v, n in cards.items():
        entries = [(next(values), next(values)) for _ in range(n)]
        require(sum(s for s, _ in entries) == total, "singleton total")
        require(max(m for _, m in entries) == best, "singleton maximum")
        post[v] = [str(Fraction(s, total)) for s, _ in entries]
        maxima[v] = [str(Fraction(m, scale)) for _, m in entries]
    require(proof["marginals"] == proof["jt_marginals"] == post, "posterior")
    require(len(proof["ve"]) == len(proof["orders"]) >= 3, "order count")
    for order, run in zip(proof["orders"], proof["ve"], strict=True):
        require(run["z"] == z and run["marginals"] == post, f"elimination order {order}")

    cells = 0
    for table in queries(proof):
        size = prod(cards[v] for v in table["scope"])
        raw = [str(Fraction(next(values), scale)) for _ in range(size)]
        require(raw == table["values"], f"joint table {table['scope']}")
        cells += size
    require(next(values, None) is None, "output length")

    if tree:
        bp = tree["proof"]
        require(tree["input"] == model and bp["states"] == states, "tree model")
        require(bp["partition"] == z and bp["marginals"] == post, "tree sums")
        require(bp["max_marginals"] == maxima, "tree maxima")
        require(set(bp["map"]) == set(cards) and score == best, "tree traceback")
        require(bp["map_weight"] == str(Fraction(best, scale)), "tree optimum")
    return states, sum(cards.values()), cells, len(proof["ve"])


def boundaries(exe):
    # One binary variable, one unary factor, no queries or evidence.
    prefix = "1 1 1 0 2 0 0 1 0 "
    high = 2**64 - 1
    invalid = [
        (prefix + "1 0 1 1", "integer out of range"),
        (prefix + "0 1 0 1", "zero mass"),
        (prefix + f"{high} 1 1 1", "addition overflow"),
        (prefix + f"1 {high} 1 2", "multiplication overflow"),
        (f"1 1 2 0 1 0 0 0 {high} 1 0 2 1", "multiplication overflow"),
        (prefix + "1 1 1 1 2", "trailing data"),
        (prefix + "1 1 1", "invalid integer"),
    ]
    for payload, error in invalid:
        result = subprocess.run([exe], input=payload, text=True, capture_output=True, timeout=5)
        if result.returncode != 1 or f"enumeration failed: {error}" not in result.stderr:
            raise ValueError(f"expected native rejection for {error}")
    return len(invalid)


def main():
    if len(sys.argv) == 1:
        exe = ROOT / "build" / "enumerate"
        subprocess.run(["make", "-s", "build/enumerate"], cwd=ROOT, check=True)
    elif len(sys.argv) == 2:
        exe = Path(sys.argv[1]).resolve()
    else:
        raise SystemExit("usage: crosscheck.py [native-enumerator]")

    with (ROOT / "data" / "certificates.jsonl").open(encoding="ascii") as stream:
        records = [json.loads(line) for line in stream]
    cases = [r for r in records if r["kind"] == "inference"]
    trees = {r["case"]: r for r in records if r["kind"] == "tree"}
    names = {r["case"] for r in cases}
    if len(cases) != 20 or len(names) != 20 or len(trees) != 5 or not trees.keys() <= names:
        raise ValueError("incomplete set of inference or tree cases")
    batch = [(r, trees.get(r["case"])) for r in cases]
    payload = "\n".join([str(len(batch)), *(request(*args) for args in batch)]) + "\n"
    result = subprocess.run([exe], text=True, input=payload, stdout=subprocess.PIPE,
                            check=True, timeout=15)
    counts = [compare(*args, line) for args, line in zip(batch, result.stdout.splitlines(),
                                                        strict=True)]
    states, singles, cells, orders = map(sum, zip(*counts))
    failures = boundaries(exe)
    print(f"enumeration: {len(cases)} cases, {states} evidence-compatible states, "
          f"{singles} singleton entries, {cells} joint entries, {orders} VE runs, "
          f"{len(trees)} tree MAPs, {failures} boundary rejections")


if __name__ == "__main__":
    main()
