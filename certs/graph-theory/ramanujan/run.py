#!/usr/bin/env python3
"""Local entry point, including when interpreter isolation is enabled."""
import argparse
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

from ramcert.certificate import analyze, encode, verify
from ramcert.examples import corpus
from ramcert.graphs import from_edges


def read_graph(source):
    """The first line contains n. Every subsequent line contains i j."""
    order = int(source.readline())
    return from_edges(order, (tuple(map(int, line.split())) for line in source))


def main():
    cmd = argparse.ArgumentParser(description=__doc__)
    actions = cmd.add_subparsers(dest="action", required=True)
    actions.add_parser("list", help="show published verdicts from the local corpus")
    actions.add_parser("analyze", help="analyze a regular graph read from stdin")
    create = actions.add_parser("certify", help="write a certificate for stdin to stdout")
    create.add_argument("--lift", action="store_true", help="include a signing census and lift")
    check = actions.add_parser("verify", help="check a certificate, default stdin")
    check.add_argument("path", type=Path, nargs="?")
    args = cmd.parse_args()
    if args.action == "verify":
        if args.path is None:
            verify(sys.stdin.buffer.read((1 << 20) + 1))
        else:
            with args.path.open("rb") as source:
                verify(source.read((1 << 20) + 1))
        print("verified")
    elif args.action == "certify":
        sys.stdout.buffer.write(encode(read_graph(sys.stdin), args.lift))
    elif args.action == "analyze":
        print(analyze(read_graph(sys.stdin)))
    else:
        print("graph n d Ramanujan RH Q-positive Q-gap")
        for name, g, mode in corpus():
            data = (ROOT / "certs" / (name + ".rc")).read_bytes()
            if verify(data) != (g, mode):
                raise ValueError("certificate belongs to a different graph or mode")
            for i, row in enumerate(s for s in data.splitlines() if s.startswith(b"verdict ")):
                print(name + ("-lift" if i else ""), len(g)*(1+i), g[0].bit_count(),
                      *row.decode("ascii").split()[2:])


if __name__ == "__main__":
    try:
        main()
    except (ValueError, ArithmeticError, OSError) as exc:
        sys.exit(f"rejected ({exc})")
