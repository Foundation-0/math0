#!/usr/bin/env python3
"""Convert search_min_support.py output into the stored file formats.

The search writes one JSON line per case with a dense dual vector y and
witness entries [side, class index, histogram, numerator], side 0 for a row
class and 1 for a column class.  The stored files use a sparse y of
[flat index, value] pairs and witness entries ["R" or "C", degree, histogram,
numerator], sorted.  This script does that conversion and nothing else.

Usage: convert_search_output.py DATA OUT_PREFIX OUT1.jsonl [OUT2.jsonl ...]
Writes OUT_PREFIX.minimum_support.json (the list stored under
"minimum_support" in CERT.json) and OUT_PREFIX.witnesses.json (the content of
MIN_SUPPORT_WITNESSES.json).  The remaining CERT.json fields come from the
verifier summary and the source header, which this script does not touch.
"""
import json
import sys
from collections import Counter

sys.dont_write_bytecode = True
from search_min_support import Case  # noqa: E402


def convert(cases, lines):
    mins, wits = [], []
    for line in lines:
        rec = json.loads(line)
        case = Case(cases[rec['case'] - 1]['rows'], cases[rec['case'] - 1]['columns'])
        mins.append({'case': rec['case'], 'y': [[i, v] for i, v in enumerate(rec['y']) if v]})
        fam = []
        for w in rec['witnesses']:
            ent = []
            for side, cls, hist, num in w['x']:
                deg = case.rdeg[cls] if side == 0 else case.cdeg[cls]
                ent.append(['R' if side == 0 else 'C', deg, hist, num])
            fam.append({'den': w['den'], 'drop': w['drop'], 'x': sorted(ent)})
        wits.append({'case': rec['case'], 'witnesses': fam})
    mins.sort(key=lambda e: e['case'])
    wits.sort(key=lambda e: e['case'])
    return mins, wits


def main():
    data, prefix, files = sys.argv[1], sys.argv[2], sys.argv[3:]
    cases = json.load(open(data))
    lines = [ln for f in files for ln in open(f) if ln.strip()]
    mins, wits = convert(cases, lines)
    seen = Counter(e['case'] for e in mins)
    if any(n > 1 for n in seen.values()):
        raise SystemExit('duplicate case in input')
    with open(prefix + '.minimum_support.json', 'w') as fh:
        fh.write(json.dumps(mins, separators=(',', ':')) + '\n')
    with open(prefix + '.witnesses.json', 'w') as fh:
        fh.write(json.dumps(wits, separators=(',', ':')) + '\n')


if __name__ == '__main__':
    main()
