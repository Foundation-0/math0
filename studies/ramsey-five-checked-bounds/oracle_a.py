"""Enumerate clique cores using ordered lists and sets of neighbours."""
import itertools
import pathlib
import sys

SPECS = {
    'six': (58, 'K6 J6'),
    'squareJ': (25, 'C4 C4 J6'),
    'triangleJ': (30, 'K3 K3 J5'),
    'squareFive': (24, 'C4 C4 K5'),
    'squareSix': (30, 'C4 C4 K6'),
}


def forbid(edges, shape):
    vertices = list(range(len(edges)))
    if shape == 'C4':
        return any(len(edges[i].intersection(edges[j])) > 1
                   for i, j in itertools.combinations(vertices, 2))

    def find(need, choices, common):
        if need == 0:
            return shape[0] == 'K' or len(common) >= 2
        for j, v in enumerate(choices):
            if len(choices) - j < need:
                break
            nxt = [w for w in choices[j+1:] if w in edges[v]]
            if find(need - 1, nxt, common & edges[v]):
                return True
        return False

    return find(int(shape[1:]) - (2 if shape.startswith('J') else 0),
                vertices, set(vertices))


def check(key, path):
    n, spec = SPECS[key]
    shapes = spec.split()
    lines = pathlib.Path(path).read_bytes().split(b'\n')
    if len(lines) != n+1 or lines.pop() or any(len(row) != n for row in lines):
        raise ValueError('format')
    colours = [[set() for _ in lines] for _ in shapes]
    for i, row in enumerate(lines):
        for j, ch in enumerate(row):
            if i == j:
                if ch != ord('.'):
                    raise ValueError('format')
            elif ch != lines[j][i] or not 48 <= ch < 48 + len(shapes):
                raise ValueError('format')
            else:
                colours[ch - 48][i].add(j)
    for graph, target in zip(colours, shapes):
        if forbid(graph, target):
            raise ValueError('copy')
    print(key, n, 'OK')


if __name__ == '__main__':
    try:
        if len(sys.argv) == 1:
            for name in SPECS:
                check(name, f'witnesses/{name}.txt')
        else:
            check(*sys.argv[1:])
    except ValueError as err:
        sys.exit(str(err))
