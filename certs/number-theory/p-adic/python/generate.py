"""Emit the deterministic reference corpus to standard output."""

import sys
from collections import defaultdict
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from common import check
from verify import FAMILIES, canonical


def generate(records):
    groups = defaultdict(list)
    for row in records:
        groups[row[0]].append(canonical(row))
    inventory = [[tag, len(lines)] for tag, lines in sorted(groups.items())]
    yield canonical([1, 1, inventory])
    for tag, count in inventory:
        group = groups[tag]
        check(count == len(set(group)), f"duplicate record in group {tag}")
        yield from sorted(group)


if __name__ == "__main__":
    sys.stdout.buffer.writelines(generate(r for family in FAMILIES for r in family.records()))
