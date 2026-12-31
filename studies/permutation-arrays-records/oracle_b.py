"""Independently contract each word and count equality lanes by subtraction."""
from pathlib import Path
import sys


def check(filename):
    file = Path(filename)
    size = int(file.stem)
    field, extra = next((s, t) for s, extensions in
                        [(7, [3]), (11, [2, 3]), (13, [2, 3, 6]), (17, [2, 3, 6, 7, 8])]
                        for t in extensions if s**2+t == size)
    square = field**2
    identity = list(range(size))
    total = (field-1)*(square-1)
    with file.open("rb") as stream:
        if stream.readline() != f"{size} {size-1} {total} 1 1\n".encode():
            raise ValueError("header")
        gen = [int(s) for s in stream.readline().split()]
        if sorted(gen) != identity:
            raise ValueError("generator")
        # Enumerate the cyclic group by successive powers.
        powers = [identity]
        current = gen
        while current != identity:
            if current in powers or len(powers) >= 1:
                raise ValueError("order")
            powers.append(current)
            current = [gen[v] for v in current]
        for alpha in powers:
            inverse = [alpha.index(i) for i in identity]
            if inverse not in powers:
                raise ValueError("inverse")
            if alpha != identity and sum(i == x for i, x in enumerate(alpha)) > 1:
                raise ValueError("fixed points")
            for beta in powers:
                if [beta[v] for v in alpha] not in powers:
                    raise ValueError("closure")
        numbers = []
        for index, line in enumerate(stream):
            data = list(map(int, line.split()))
            if sorted(data) != identity:
                raise ValueError("alphabet")
            factor, label = divmod(index, square-1)
            factor += 1
            contracted = data[:square]
            for j, y in enumerate(data[square:]):
                where = data.index(square+j)
                if max(where, y) >= square:
                    raise ValueError("new positions")
                if (where % field-j*(where//field)-factor) % field:
                    raise ValueError("input line")
                if (y % field-(extra+j)*(y//field)-factor) % field:
                    raise ValueError("output line")
                contracted[where] = y
            anchor = contracted[factor]
            if anchor//field*field+(anchor-factor) % field != label+1:
                raise ValueError("translation")
            for i, v in enumerate(contracted):
                if (v//field-anchor//field-factor*(i//field)) % field:
                    raise ValueError("first coordinate")
                if (v % field-anchor % field-factor*(i % field-factor)) % field:
                    raise ValueError("second coordinate")
            for action in powers:
                word = 0
                for symbol in data:
                    word = (word << 10) | action[symbol]
                numbers.append(word)
    if len(numbers) != total or len(set(numbers)) != total:
        raise ValueError("cardinality")
    # Base 1024, symbols below 512. Per lane the two high bits survive
    # guarded subtractions in both directions exactly when the symbols tie.
    bits = sum(512 << (10*i) for i in identity)
    packed = [(u, u+bits) for u in numbers]
    maximum = 0
    for j, (v, high) in enumerate(packed):
        for u, lifted in packed[:j]:
            cnt = ((lifted-v) & (high-u) & bits).bit_count()
            if cnt > maximum:
                maximum = cnt
                if cnt > 1:
                    raise ValueError("distance")
    if maximum != 1:
        raise ValueError("minimum")
    print(size, size-maximum, total, total*(total-1)//2, flush=True)


if __name__ == "__main__":
    for arg in sys.argv[1:] or sorted(Path("arrays").glob("*.pa"), key=lambda f: int(f.stem)):
        check(arg)
