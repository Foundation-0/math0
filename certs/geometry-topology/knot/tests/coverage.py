"""Cover all indecomposable small knot diagrams by explicit diagram moves."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))

from small import representation, shadows
from knotcert.catalog import catalog, dowker
from knotcert.diagram import inspect, require
from knotcert.hard import _diagram, _moves


def open_arcs(w, signs):
    """Delete every possible consecutive overpass or underpass."""
    for i, start in enumerate(w):
        word = w[i:] + w[:i]
        removed = set()
        for x in word:
            if x * start < 0:
                break
            removed.add(abs(x))
            arc = [v for v in word if abs(v) not in removed]
            for visits in arc, arc[::-1]:
                if not visits:
                    yield b''
                    continue
                labels = {}
                first = signs[abs(visits[0])-1]
                # Name crossings by first occurrence. The low two bits record
                # over/under relative to the bridge and sign relative to first.
                yield bytes(4*labels.setdefault(abs(y), len(labels)) +
                            (start*y > 0) + 2*(signs[abs(y)-1] == first)
                            for y in visits)


def flypes(w, signs):
    """Rotate a connected four-port disk with a neighboring crossing."""
    pd = _diagram(w, signs)
    mate, seen = {}, {}
    for i, row in enumerate(pd):
        for j, label in enumerate(row[1:]):
            d = 4*i+j
            if label in seen:
                mate[d], mate[seen[label]] = seen[label], d
            seen[label] = d
    for mask in range(1, 1 << len(pd)):
        if not 2 <= mask.bit_count() <= len(pd)-2:
            continue

        def inside(d):
            return (mask >> (d//4)) & 1

        cut = [d for d, h in mate.items() if inside(d) and not inside(h)]
        if len(cut) != 4:
            continue
        # Walk counterclockwise around the regular neighborhood.
        order = []
        d = cut[0]
        while d not in order:
            order.append(d)
            while True:
                d = 4*(d//4) + (d+1) % 4
                if d in cut:
                    break
                d = mate[d]
        if len(order) != 4:
            continue
        for i in range(4):
            lower, upper, a, b = order[i:] + order[:i]
            x = mate[upper]//4 + 1
            if mate[lower] != 4*(x-1) + (mate[upper]+1) % 4:
                continue
            if any(mate[d]//4 == x-1 for d in (a, b)):
                continue
            # The crossing moves to the other side. The horizontal
            # half-turn of the disk exchanges all local over/under data.
            insert = {}
            for west, east in ((a, upper), (b, lower)):
                label = pd[west//4][west % 4 + 1]
                insert[label] = x if mate[east] % 2 else -x
            result = []
            for label, y in enumerate(w, 1):
                if abs(y) != x:
                    result.append(-y if (mask >> (abs(y)-1)) & 1 else y)
                if label in insert:
                    result.append(insert[label])
            yield _diagram(tuple(result), signs)


class Reduction:
    """Union diagram classes. None marks access to a strictly smaller size."""

    def __init__(self):
        self.arcs = {b'': None}
        self.parent = {None: None}

    def root(self, x):
        while self.parent[x] != x:
            self.parent[x] = self.parent[self.parent[x]]
            x = self.parent[x]
        return x

    def join(self, x, y):
        a, b = self.root(x), self.root(y)
        if a is None:
            self.parent[b] = None
        else:
            self.parent[a] = b

    def insert(self, key, pd):
        word, = inspect(pd)['gauss']
        signs = tuple(row[0] for row in pd)
        self.parent[key] = key
        for arc in open_arcs(word, signs):
            self.join(key, self.arcs.setdefault(arc, key))
        return word, signs


def main():
    cases = catalog()
    proof = Reduction()
    for n, count in enumerate((1, 1, 2, 3, 7, 21), 3):
        states = {}
        for code, signs in shadows(n):
            for mask in range(0, 1 << n, 2):
                key = code, signs, mask
                states[key] = proof.insert(key, dowker(*key))

        def classes():
            return {proof.root(k) for k in states} - {None}

        bridges = len(classes())
        for key, (word, signs) in states.items():
            if proof.root(key) is not None and key[2]:
                if any(len(face) <= 2 for face, _ in _moves(word, signs)):
                    proof.join(key, None)
        reductions = len(classes())
        for key, (word, signs) in states.items():
            if not key[2]:
                for pd in flypes(word, signs):
                    target = representation(pd)
                    require(target in states, 'flype target')
                    proof.join(key, target)
        names = [representation(cases[f'{n}_{i}'][0]) for i in range(1, count+1)]
        roots = {proof.root(k) for k in names}
        require(len(roots) == count and roots == classes(), 'incomplete coverage')
        print(f'n={n} assignments={len(states)} after_bridges={bridges} '
              f'after_reductions={reductions} after_flypes={len(roots)}')
        for key in states:
            proof.join(key, None)


if __name__ == '__main__':
    main()
