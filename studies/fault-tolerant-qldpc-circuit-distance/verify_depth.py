"""Independent resolution checker for the six-tick obstruction."""
import json
from pathlib import Path


def six_tick_clauses(code):
    """Return lexicographically ordered clauses. Every legal schedule or
    its time reversal extends to a satisfying assignment.
    """
    rows = code['hx'] + code['hz']
    nx = len(code['hx'])
    if any(sorted(set(row)) != row or any(type(q) is not int or q < 0 or q >= code['n']
                                          for q in row) for row in rows):
        raise ValueError('invalid check support')
    edges = [(i, q) for i, row in enumerate(rows) for q in sorted(row)]
    values = {e: tuple(range(j*6+1, j*6+7)) for j, e in enumerate(edges)}
    axioms = set()

    def exclusive(items):
        for i, a in enumerate(items):
            for b in items[i+1:]:
                axioms.add(tuple(sorted((-a, -b))))

    # Each edge has exactly one of six times.
    for times in values.values():
        axioms.add(times)
        exclusive(times)
    # Incident edges have distinct times. A degree-six wire must be busy.
    for k, size in enumerate((len(rows), code['n'])):
        for wire in range(size):
            incident = [values[e] for e in edges if e[k] == wire]
            for same_time in zip(*incident):
                exclusive(same_time)
                if len(same_time) == 6:
                    axioms.add(tuple(sorted(same_time)))
    # A Boolean for each overlapping pair is true when X precedes Z.
    # Include both support implications in each direction.
    order = 6*len(edges)
    for x in range(nx):
        for z in range(nx, len(rows)):
            common = set(rows[x]).intersection(rows[z])
            if not common:
                continue
            if len(common) != 2:
                raise ValueError('expected overlap two')
            order += 1
            for q in common:
                for i, j, sign in ((x,z,order), (z,x,-order)):
                    for t, u in enumerate(values[i, q]):
                        for truth, allowed in ((sign, range(t+1, 6)), (-sign, range(t))):
                            axioms.add(tuple(sorted([-u, -truth] + [values[j,q][v] for v in allowed])))
    # Reversal exchanges the first three slots and the last three.
    axioms.add(values[edges[0]][:3])
    return sorted(axioms)


def masks(clause):
    return (sum(1 << i for i in clause if i > 0),
            sum(1 << -i for i in clause if i < 0))


def rows(path):
    for part in sorted(path.glob('*.csv')):
        with part.open('rb') as f:
            yield from f


def verify_depth(code, path=Path(__file__).resolve().parent/'results'/'depth113'):
    """Each CSV record lists earlier 1-based clause numbers in left-to-right
    resolution order. No pivots, derived clauses, or solver are trusted.
    """
    clauses = [None] + list(map(masks, six_tick_clauses(code)))
    begin = len(clauses)
    steps = 0
    for line in rows(path):
        refs = map(int, line.split(b','))
        start = next(refs)
        if start <= 0 or start >= len(clauses):
            raise ValueError('invalid initial clause')
        a, b = clauses[start]
        for j in refs:
            if j <= 0 or j >= len(clauses):
                raise ValueError('invalid reason')
            x, y = clauses[j]
            pivot = (a & y) | (b & x)
            if pivot.bit_count() != 1:
                raise ValueError('expected one complementary pair')
            a, b = (a | x) ^ pivot, (b | y) ^ pivot
            steps += 1
        clauses.append((a,b))
    if len(clauses) == begin or clauses[-1] != (0,0):
        raise ValueError('missing empty clause')
    return (begin-1, len(clauses)-begin, steps)


if __name__ == '__main__':
    root = Path(__file__).resolve().parent
    print(verify_depth(json.loads((root/'results/codes/113-10-9.json').read_text())))
