"""Start at the missing pair for J, count two-step walks for squares."""
from pathlib import Path
from sys import argv, exit

# A negative order allows one missing edge. Zero denotes a square.
catalogue = [
    ('six', 58, (6, -6)),
    ('squareJ', 25, (0, 0, -6)),
    ('triangleJ', 30, (3, 3, -5)),
    ('squareFive', 24, (0, 0, 5)),
    ('squareSix', 30, (0, 0, 6)),
]


def validate(record, filename):
    label, order, goals = record
    data = Path(filename).read_bytes()
    if len(data) != order * (order + 1):
        exit('format')
    masks = [[0] * order for goal in goals]
    for v in range(order):
        start = v * (order + 1)
        if data[start + v] != 46 or data[start + order] != 10:
            exit('format')
        for u in range(v):
            digit = data[start + u]
            if digit != data[u * (order + 1) + v] or digit not in b'012'[:len(goals)]:
                exit('format')
            layer = masks[digit - 48]
            layer[u] |= 1 << v
            layer[v] |= 1 << u

    def clique(pool, size):
        # Branch on including or excluding the largest remaining vertex.
        while pool.bit_count() >= size:
            if size == 1:
                return True
            last = pool.bit_length() - 1
            pool ^= 1 << last
            if clique(pool & adj[last], size - 1):
                return True
        return False

    for goal, adj in zip(goals, masks):
        if goal > 0:
            if clique((1 << order) - 1, goal):
                exit('copy')
        elif goal < 0:
            for p in range(order):
                for q in range(p):
                    if clique(adj[p] & adj[q], -goal - 2):
                        exit('copy')
        else:
            for p, neighbours in enumerate(adj):
                ends = 0
                while neighbours:
                    step = neighbours & -neighbours
                    neighbours -= step
                    reachable = adj[step.bit_length() - 1] ^ (1 << p)
                    if ends & reachable:
                        exit('copy')
                    ends |= reachable
    print(f'{label} {order} OK')


if len(argv) == 1:
    for item in catalogue:
        validate(item, Path('witnesses', item[0] + '.txt'))
elif len(argv) == 3:
    validate(next(item for item in catalogue if item[0] == argv[1]), argv[2])
else:
    exit(2)
