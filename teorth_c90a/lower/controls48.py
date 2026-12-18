"""Negative controls and a concrete failed deletion at x=1894."""
import runpy
import sys
from functools import cache
from pathlib import Path

api = runpy.run_path(str(Path(__file__).with_name('audit48.py')))
graph, small, outer, rup, cnf = (api[name] for name in
                               ('graph', 'small', 'outer', 'rup', 'same_dimacs'))


def point(tree, starts, x):
    """All hits on one nonnegative integer, including the closing classes."""
    @cache
    def descend(i, powers):
        if i == 1:
            return [1]
        p, ray, edges = tree[i]
        if not p:
            return [m for _, j in edges for m in descend(j, powers)]
        used = dict(powers)
        y = x // used.get(p, 1)
        factor = p
        if ray:
            while y % p == p-1:
                y //= p
                factor *= p
            if factor > p**(491 * len(starts[p])):
                return []
        used[p] = used.get(p, 1) * factor
        for d, j in edges:
            if y % p == d:
                return [factor*m for m in descend(j, tuple(sorted(used.items())))]
        return []

    found = descend(len(tree)-1, ())
    for p, words in starts.items():
        for j, word in enumerate(sorted(words, key=lambda w: (len(w), w))):
            base = -1
            for digit in reversed(word):
                base = base * p + digit
            # Only the closing class for d=x mod 491 can hit.
            power = p**(len(word) + j*491 + x%491 + 1)
            if (x-base) % power == 0:
                found.append(491 * power)
    return found


def covering_leaf(moduli, minimum):
    if not moduli:
        raise ValueError('uncovered leaf')
    if min(moduli) < minimum:
        raise ValueError('minimum violated')


def check(base):
    count = 0

    def reject(message, func, *args):
        nonlocal count
        try:
            func(*args)
        except ValueError as ex:
            if str(ex) != message:
                raise
            count += 1
            return
        raise RuntimeError(f'accepted {message}')

    with (base/'tree.dat').open('rb') as f:
        tree, _, starts = graph(f)
    hits = point(tree, starts, 1894)
    if hits != [48]:
        raise RuntimeError("wrong point evaluation")
    covering_leaf(hits, 48)
    reject("minimum violated", covering_leaf, hits, 49)
    reject("uncovered leaf", covering_leaf, [n for n in hits if n != 48], 49)
    print("point=1894 hits=[48] after_deletion=[]")

    def tiny(node, *more):
        lines = [node, *more]
        return iter([str(2 + len(lines)), '0 0', '0 0', *lines, '0 0 0 2'])

    reject("invalid prime", graph, tiny('9 0 0 1'))
    reject("invalid prime", graph, tiny('491 0 0 1'))
    reject("invalid arrow", graph, tiny('0 1 0 1'))
    reject("digit outside alphabet", graph, tiny('2 1 1 1'))
    reject("digit outside alphabet", graph, tiny('3 0 3 1'))
    reject("unordered digits", graph, tiny('3 0 1 1 0 1'))
    reject("bad reference", graph, tiny('2 0 0 2'))
    reject("axis below arrow", graph, tiny('2 0 0 1', '2 1 0 2'))
    bad, masks, _ = graph(tiny('89 1 0 1 1 1'))
    reject("duplicate continuation", outer, bad, masks, [89], 2)
    reject("unfinished table", outer, bad, masks, [83], 2)
    bad, _, _ = graph(tiny('3 0 0 1 1 1'))
    reject("duplicate modulus in small tree", small, bad, [2])
    bad, _, _ = graph(tiny('2 1 0 1', '2 0 1 1', '2 0 1 3'))
    reject("duplicate modulus in small tree", small, bad, [2, 4])

    db = [None, (1,), (-1,)]
    if rup([b'3 0 1 2 0'], db.copy()) != 1:
        raise RuntimeError('RUP sanity check failed')
    reject("CNF mismatch", cnf, iter([b'p cnf 1 2', b'-1 0', b'-1 0']), 1, db)
    reject("LRAT indexing", rup, [b'4 0 1 2 0'], db.copy())
    reject("invalid RUP hint", rup, [b'3 0 1 3 0'], db.copy())
    reject("no RUP contradiction", rup, [b'3 0 1 0'], db.copy())
    reject("non-unit hint", rup, [b'3 0 1 2 0'], [None, (1, 2), (-1,)])
    reject("no final empty clause", rup, [b'3 1 0 1 0'], db.copy())
    print(f"negative_controls={count}/{count}")


if __name__ == '__main__':
    check(Path(sys.argv[1]))
