"""Check all proofs independently of their construction."""

import argparse
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import cancellation
import certificates
import lattices
import stirling


def check(tables, orders, traces):
    counts = stirling.verify(tables)
    counts.update(lattices.verify(orders))
    for order in orders:
        if order["kind"] == "partition":
            n = order["n"]
            sizes = [0] * (n + 1)
            for word in order["elements"]:
                sizes[max(word) + 1] += 1
            if sizes != tables["S"][n] or sum(sizes) != tables["bell"][n]:
                raise ValueError(f"partition ranks disagree with Stirling row {n}")
    counts.update(cancellation.verify(traces, tables))
    return counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native", type=Path, help="export checked test vectors")
    args = parser.parse_args()
    tables, orders, traces = certificates.read()
    print("Exact checks", check(tables, orders, traces))
    for case in traces:
        print("n={n} k={k} exact=0 largest={largest} binary64={residual}".format(**case))
    if args.native:
        import corpus
        with args.native.open("wb") as stream:
            corpus.write(stream, tables, orders)


if __name__ == "__main__":
    main()
