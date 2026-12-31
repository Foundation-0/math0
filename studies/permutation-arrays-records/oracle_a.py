"""Check the coefficient formula, group closure and all Hamming distances."""
from itertools import combinations
from pathlib import Path
import sys

PLAN = {52: 7, 123: 11, 124: 11, 171: 13, 172: 13, 175: 13,
        291: 17, 292: 17, 295: 17, 296: 17, 297: 17}


def require(flag):
    if not flag:
        raise ValueError("bad certificate")


def compose(x, y):
    return tuple(x[k] for k in y)


def verify(path):
    n = int(path.stem)
    p = PLAN[n]
    q = p*p
    r = n-q
    one = tuple(range(n))
    with path.open(encoding="ascii") as f:
        length, d, m, order, count = map(int, next(f).split())
        require((length, d, m, order, count) == (n, n-1, (p-1)*(q-1), 1, 1))

        def read():
            w = tuple(map(int, next(f).split()))
            require(tuple(sorted(w)) == one)
            return w

        generators = [read() for _ in range(count)]
        group = {one}
        queue = [one]
        while queue:
            g = queue.pop()
            for h in generators:
                x = compose(h, g)
                if x not in group:
                    group.add(x)
                    require(len(group) <= order)
                    queue.append(x)
        require(len(group) == order)
        for g in group:
            require(all(compose(g, h) in group for h in group))
            require(any(compose(g, h) == one for h in group))
            require(g == one or sum(i != v for i, v in enumerate(g)) >= d)
        expanded = set()
        for a in range(1, p):
            inv = pow(a*r, -1, p)
            for t in range(1, q):
                b, c = divmod(t, p)
                w = read()
                expected = [((a*x+b) % p)*p + (a*(y-a)+c+a) % p
                            for x in range(p) for y in range(p)]
                for j in range(r):
                    x = ((c-(j+r)*b)*inv) % p
                    at = x*p+(a+j*x) % p
                    expected.append(expected[at])
                    expected[at] = q+j
                require(tuple(expected) == w)
                expanded.update(compose(g, w) for g in group)
        require(f.read() == "" and len(expanded) == order*m)
    # Each XOR digit is smaller than 2**k. Adding 2**k-1 sets its
    # guard bit exactly for a mismatch. No carry reaches the next digit.
    k = n.bit_length()
    step = k+1
    units = ((1 << (step*n))-1) // ((1 << step)-1)
    guard = units << k
    bias = guard-units
    words = [sum(v << (step*i) for i, v in enumerate(w)) for w in expanded]
    least = min((((u ^ v)+bias) & guard).bit_count() for u, v in combinations(words, 2))
    require(least == d)
    print(n, least, len(words), len(words)*(len(words)-1)//2, flush=True)


if __name__ == "__main__":
    for name in sys.argv[1:] or [Path("arrays") / f"{n}.pa" for n in PLAN]:
        verify(Path(name))
