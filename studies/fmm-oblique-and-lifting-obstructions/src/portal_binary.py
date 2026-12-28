"""Independent coefficient check of the public binary 4 by 4 by 5 reference."""
from hashlib import sha256
from pathlib import Path
import re
import sys


def main():
    data = Path(sys.argv[1]).read_bytes()
    if sha256(data).hexdigest() != '3b134ae7c85225084185dc02d98c3889b11038b796bd37b85f7913472b0e15b7':
        raise ValueError('expected the referenced 60-term expression')
    lines = data.decode('ascii').splitlines()
    tensor = [[0] * 20 for i in range(16)]
    count = 0
    for line in lines:
        rows = []
        for group, name, height, width in zip(line.split('*'), 'abc', [4, 4, 5], [4, 5, 4], strict=True):
            entries = []
            for term in group[1:-1].split('+'):
                if not re.fullmatch(name + f'[1-{height}][1-{width}]', term):
                    raise ValueError(term)
                entries.append((int(term[1])-1)*width + int(term[2])-1)
            rows.append(entries)
            count += len(entries)
        u, v, w = rows
        for i in u:
            for j in v:
                for t in w:
                    tensor[i][j] ^= 1 << t
    for i in range(16):
        for j in range(20):
            expected = 1 << ((j%5)*4 + i//4) if i%4 == j//5 else 0
            if tensor[i][j] != expected:
                raise ValueError((i, j))
    print('4x4x5 F2', len(lines), 'products,', count-2*len(lines)-20, 'direct sums, 6400 coefficients')


if __name__ == '__main__':
    main()
