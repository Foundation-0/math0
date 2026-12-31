"""Generate minimum-depth schedules for four edited matrices.

A cyclic parent supplies optional equality constraints on the surviving
edge colors. All collision and parity tests use the actual edited matrices.
"""
import json
import sys
from pathlib import Path

from schedule import search

# Group order, inner factor, omitted data coordinates, prototype rows.
# Each half of the row list refers to one Pauli type, X first.
templates = {
    136: (35, 1, [35, 37, 105, 107], [
        [5, 18, 22, 60, 72, 75, 132], [19, 66, 67, 75, 107, 125, 136],
        [30, 39, 50, 68, 86, 108, 109], [30, 33, 43, 83, 87, 100, 115]]),
    118: (62, 2, [21, 30, 51, 55, 97, 106], [
        [0, 16, 23, 61, 62, 115, 121], [0, 5, 11, 62, 65, 103, 108]]),
}


def color_classes(c):
    n = c['n']
    p, f, omit, base = templates[n]
    avail = [q for q in range(n + len(omit)) if q not in omit]
    project = {}
    for i, row in enumerate(c['hx'] + c['hz']):
        fits = []
        for b, proto in enumerate(base):
            if (i < len(c['hx'])) != (b < len(base)//2):
                continue
            for shift in range(p):
                image = {}
                for a in proto:
                    site = a//p*p + f*((a//f + shift//f) % (p//f)) + ((a + shift) % f)
                    image[site] = a
                if all(avail[q] in image for q in row):
                    fits.append((b, image))
        if len(fits) != 1:
            raise ValueError((i, row, fits))
        b, image = fits[0]
        for q in row:
            project[i, q] = (b, image[avail[q]])
    return project


def generate(slug):
    c = json.loads(Path(f'results/codes/{slug}.json').read_text())
    if c['n'] in templates:
        kwargs = dict(labels=color_classes(c))
    elif c['n'] == 113:
        kwargs = {}
    else:
        kwargs = dict(solver='kissat404', limit=None)
    solution = next(search(slug, int(c['n'] == 113), 1, **kwargs))
    Path(f'work/{slug}.opt').write_text(json.dumps(solution, separators=(',', ':')) + '\n')


if __name__ == '__main__':
    Path('work').mkdir(exist_ok=True)
    for name in sys.argv[1:] or ['113-10-9', '118-10-11', '136-14-11', '63-13-8']:
        generate(name)
