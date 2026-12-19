"""Isolated entry point. Run with python3 -I -B run.py --help."""
import argparse
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

from knotcert.catalog import catalog
from knotcert.cert import compute, corpus, fields
from knotcert.table import table
from knotcert.diagram import braid, orient, require


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest='command', required=True)
    commands.add_parser('emit', help='emit the complete certificate to stdout')
    commands.add_parser('table', help='render a Markdown table of invariants')
    check = commands.add_parser('verify', help='check all records and comparisons')
    check.add_argument('file', type=Path, nargs='?', default=ROOT/'data'/'certificates.txt')
    show = commands.add_parser('show', help='print a catalog case as JSON')
    show.add_argument('name', choices=catalog().keys())
    artin = commands.add_parser('braid', help='close a signed Artin word')
    artin.add_argument('width', type=int)
    artin.add_argument('word', nargs='*', type=int)
    planar = commands.add_parser('pd', help='read PD four-tuples or signed five-entry rows as a JSON array')
    planar.add_argument('rows')
    planar.add_argument('--loose', type=int, default=0)
    args = parser.parse_args()
    if args.command == 'emit':
        sys.stdout.write(corpus()[0])
    elif args.command == 'table':
        sys.stdout.write(table(corpus()[1]))
    elif args.command == 'verify':
        with args.file.open('rb') as source:
            _, results = corpus(source.read(1_000_000).decode('ascii'))
        print(f"verified {len(results)} records")
    elif args.command == 'show':
        pd, loose, width, word = catalog()[args.name]
        result = compute(args.name, pd, loose)
        print(json.dumps(dict(pd=pd, loose=loose, width=width, word=word, **result),
                         indent=2, sort_keys=True))
    else:
        if args.command == 'braid':
            require(len(args.word) <= 16, "braid limit")
            source = (*braid(args.width, args.word), args.width, args.word)
        else:
            rows = json.loads(args.rows, parse_float=str, parse_constant=str)
            require(type(rows) is list and all(type(r) is list for r in rows), "PD array")
            source = (orient(rows), args.loose, 0, ())
        print(' '.join(fields('custom', source, compute('custom', *source[:2]))))


if __name__ == '__main__':
    try:
        main()
    except (OSError, ValueError, RecursionError) as exc:
        sys.exit(f"rejected {exc}")
