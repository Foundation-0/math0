#!/usr/bin/env python3
"""Split the math0 Lean modules into shards that CI builds on separate runners.

Usage: scripts/lean_shards.py K N
Prints, one per line, the modules shard K (1-based) of N builds: Math0.Audit, then the shard's
statements, then the shard's results, largest first so that the two modules verify.sh builds
at once are of similar size.

Every result goes, together with the Math0.Statements.* module it imports, to exactly one shard;
every statement listed in Math0/Statements.lean is in some shard. Shards are balanced by source
size (a rough proxy for build time). The split only decides where a module is built: the final
CI job still builds the root modules and counts every statement check, so a module missing from
every shard would be built there, never skipped.
"""
import os
import sys

LEAN = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'lean')


def imports(path):
    with open(path, encoding='utf-8') as f:
        return [line[len('import '):].strip() for line in f if line.startswith('import ')]


def source(mod):
    return os.path.join(LEAN, *mod.split('.')) + '.lean'


def main():
    if len(sys.argv) != 3:
        sys.exit('usage: lean_shards.py K N')
    k, n = int(sys.argv[1]), int(sys.argv[2])
    if not 1 <= k <= n:
        sys.exit(f'error: shard {k} is not between 1 and {n}')
    statements = imports(os.path.join(LEAN, 'Math0', 'Statements.lean'))
    results = [m for m in imports(os.path.join(LEAN, 'Math0.lean'))
               if m not in ('Math0.Audit', 'Math0.Statements')]
    # A group is a result plus the statements it imports; statements no result imports stand alone.
    groups, claimed = [], set()
    for r in results:
        stmts = [m for m in imports(source(r)) if m in statements]
        claimed.update(stmts)
        groups.append(stmts + [r])
    groups += [[s] for s in statements if s not in claimed]
    size = lambda mod: os.path.getsize(source(mod))
    weight = lambda g: sum(size(m) for m in g)
    # Longest processing time first: heaviest group to the lightest shard. Ties break by name,
    # so every runner computes the same split.
    bins, load = [[] for _ in range(n)], [0] * n
    for g in sorted(groups, key=lambda g: (-weight(g), g[-1])):
        i = load.index(min(load))
        bins[i].append(g)
        load[i] += weight(g)
    mine = [m for g in bins[k - 1] for m in g]
    order = lambda mods: sorted(mods, key=lambda m: (-size(m), m))
    print('Math0.Audit')
    for m in order([m for m in mine if m in statements]) + order([m for m in mine if m not in statements]):
        print(m)


if __name__ == '__main__':
    main()
