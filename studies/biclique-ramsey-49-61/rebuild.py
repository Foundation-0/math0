"""Regenerate the matrices from finite-field arithmetic and compare the proof inputs."""
from pathlib import Path
import re


def build(n):
    if n == 49:
        # a + b*i is represented by (a,b), with i*i = -1.
        zero, one = (0, 0), (1, 0)

        def difference(x, y):
            return ((x[0] - y[0]) % 7, (x[1] - y[1]) % 7)

        def advance(x):
            a, b = x
            return ((2*a - b) % 7, (a + 2*b) % 7)
    else:
        zero, one = 0, 1

        def difference(x, y):
            return (x - y) % 61

        def advance(x):
            return 2*x % 61

    vertices = [zero]
    x = one
    for _ in range(n-1):
        vertices.append(x)
        x = advance(x)
    if x != one or len(set(vertices)) != n:
        raise ValueError('incomplete power list')
    steps = {v for e, v in enumerate(vertices[1:])
             if (e % 4 < 2 if n == 49 else e % 2 == 0)}
    lines = [''.join('x' if u == v else '1' if difference(u, v) in steps else '0'
                     for v in vertices) for u in vertices]
    permutation = [vertices.index(difference(one, v)) for v in vertices]
    return ('\n'.join(lines) + '\n').encode('ascii'), permutation


def main():
    root = Path(__file__).resolve().parent
    proof = (root / 'lean/Bicliques.lean').read_text(encoding='utf-8')
    for n in (49, 61):
        raw, permutation = build(n)
        if raw != (root / f'p{n}.txt').read_bytes():
            raise ValueError('matrix differs from field construction')
        packed = re.findall(rf'^def graph{n} : Graph := ⟨{n}, ([0-9]+)⟩$', proof, re.M)
        flip = re.findall(rf'^private def flip{n} \(i : Nat\) := \(([0-9]+) >>> \(6 \* i\)\) % 64$', proof, re.M)
        if len(packed) != 1 or len(flip) != 1:
            raise ValueError('missing or duplicate literals')
        matrix = int(packed[0])
        for index, entry in enumerate(raw.replace(b'\n', b'')):
            if ((matrix >> index) % 2) != int(entry == ord('1')):
                raise ValueError('edge mismatch in proof')
        action = int(flip[0])
        if [action >> (6*i) & 63 for i in range(n)] != permutation:
            raise ValueError('reflection mismatch in proof')
        if matrix >> (n*n) or action >> (6*n):
            raise ValueError('extra packed digits')
        print(n, 'construction, matrix, proof bits and reflection agree')


if __name__ == '__main__':
    main()
