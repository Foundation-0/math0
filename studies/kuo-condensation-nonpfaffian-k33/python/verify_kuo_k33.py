"""Reconstruct every certificate field from the study's fixed inputs."""
import hashlib
import json
import sys
from fractions import Fraction
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def det(matrix):
    """Gaussian elimination over the rationals, with row exchanges."""
    a = [list(map(Fraction, row)) for row in matrix]
    result = Fraction(1)
    for k in range(len(a)):
        pivot = next((i for i in range(k, len(a)) if a[i][k]), None)
        if pivot is None:
            return 0
        if pivot != k:
            a[k], a[pivot] = a[pivot], a[k]
            result = -result
        result *= a[k][k]
        for i in range(k + 1, len(a)):
            if a[i][k]:
                r = a[i][k] / a[k][k]
                for j in range(k + 1, len(a)):
                    a[i][j] -= r * a[k][j]
    require(result.denominator == 1, "nonintegral determinant")
    return result.numerator


def matchings(a):
    """Count assignments by the subset of columns still available."""
    rows = [sum(1 << j for j, x in enumerate(row) if x) for row in a]
    cache = {0: 1}

    def visit(mask):
        if mask not in cache:
            candidates = rows[len(rows) - mask.bit_count()] & mask
            count = 0
            while candidates:
                bit = candidates & -candidates
                count += visit(mask ^ bit)
                candidates ^= bit
            cache[mask] = count
        return cache[mask]

    return visit((1 << len(a)) - 1)


def signing(mask, hole=None):
    return [[0 if 3*i+j == hole else 1-2*((mask >> (3*i+j)) & 1)
             for j in range(3)] for i in range(3)]


def obstruction():
    values = [det(signing(mask)) for mask in range(1 << 9)]
    perm = matchings(signing(0))
    bound = max(map(abs, values))
    require(perm == 6 and bound == 4 and all(d % 4 == 0 for d in values), "K33")
    hist = [values.count(d) for d in (-bound, 0, bound)]
    require(sum(hist) == len(values) and hist[0] == hist[2], "distribution")
    controls = []
    for hole in range(9):
        count = matchings(signing(0, hole))
        mask = next(m for m in range(1 << 9) if det(signing(m, hole)) == count)
        require(count == 4, "edge deletion")
        controls.append([hole, mask, count, det(signing(mask, hole))])
    return values, [perm, bound, *hist], controls


def kuo(black, white, weight, corners):
    a, b, c, d = corners
    require(a in black and c in black and b in white and d in white, "boundary")
    row = []
    for gone in ((), corners, (a, b), (c, d), (a, d), (b, c)):
        matrix = [[weight(x, y) for y in white if y not in gone]
                  for x in black if x not in gone]
        m, signed = matchings(matrix), det(matrix)
        require(m == abs(signed), "inherited Kasteleyn signing")
        row.extend([m, signed])
    g, center, ab, cd, ad, bc = row[::2]
    require(g*center == ab*cd + ad*bc, "graphical condensation")
    return row


def cycle(m):
    black, white = list(range(0, 2*m, 2)), list(range(1, 2*m, 2))

    def edge(i, j):
        return int((i-j) % (2*m) in (1, 2*m-1))

    def signed(i, j):
        return (-1)**(m-1) if i == 0 and j == 2*m-1 else edge(i, j)

    plain = det([[edge(i, j) for j in white] for i in black])
    row = kuo(black, white, signed, (0, 1, 2, 3))
    require(plain == 1 + (-1)**(m-1) and row[0] == 2, "cycle parity")
    return [2*m, plain, *row]


def lattice(w, h, diamond=False):
    points = [(x, y) for y in range(h) for x in range(w) if not diamond or
              abs(2*x+1-w) + abs(2*y+1-h) <= w]
    left = points[0][0]
    right = w-left-1
    corners = ((left, 0), (right, 0), (right, h-1), (left, h-1))
    black = [(x, y) for x, y in points if (x+y-left) % 2 == 0]
    white = [v for v in points if v not in black]

    def signed(u, v):
        x, y = u
        i, j = v
        if abs(x-i)+abs(y-j) != 1:
            return 0
        return -1 if x == i and x % 2 else 1

    row = kuo(black, white, signed, corners)
    if diamond:
        n = w // 2
        require(row[0] == 2**(n*(n+1)//2), "Aztec count")
    if w == h == 4 and not diamond:
        require(row[0] == 36, "square count")
    return [w, h, *row]


def dodgson(a):
    nw, ne, sw, se = [det([r[j:j+len(a)-1] for r in a[i:i+len(a)-1]])
                      for i in range(2) for j in range(2)]
    d, center = det(a), det([r[1:-1] for r in a[1:-1]])
    require(d*center == nw*se-ne*sw, "Dodgson")
    return [d, center, nw, se, ne, sw]


def pf(s, indices):
    if not indices:
        return 1
    first, *rest = indices
    return sum((-1)**j * s[first][k] * pf(s, rest[:j]+rest[j+1:])
               for j, k in enumerate(rest))


def algebra():
    records = {key: [] for key in ("dj3", "dj4", "pf4", "pf6", "plucker")}
    for seed in range(16):
        state = seed
        data = []
        for _ in range(16):
            state = (109*state + 89) % 1021
            data.append(state % 19 - 9)
        for n in (3, 4):
            records[f"dj{n}"].append(dodgson([data[i*n:i*n+n] for i in range(n)]))
        s = [[0]*6 for _ in range(6)]
        entries = iter(data)
        for i in range(6):
            for j in range(i+1, 6):
                s[i][j] = next(entries)
                s[j][i] = -s[i][j]
        for n in (4, 6):
            p, d = pf(s, list(range(n))), det([r[:n] for r in s[:n]])
            require(d == p*p, "Pfaffian square")
            records[f"pf{n}"].append([p, d])
        terms = [pf(s, [i for i in range(6) if i not in gone]) for gone in
                 ((), (0, 1, 2, 3), (0, 1), (2, 3), (0, 2), (1, 3), (0, 3), (1, 2))]
        p, q, a, b, c, d, e, f = terms
        require(p*q == a*b-c*d+e*f, "Plucker")
        records["plucker"].append(terms)
    return records


def negative_control():
    n = 1 << 54
    exact = dodgson([[n+2, 0, n], [0, 1, 0], [1, 0, 1]])
    # The only inexact operations in this oracle.
    nw, se, ne, sw = map(float, exact[2:])
    rounded = nw*se - ne*sw
    require(sys.float_info.mant_dig == 53 and exact[0] == 2 and rounded == 0, "binary64")
    return [n, *exact, int(rounded)]


def compute():
    signs, histogram, holes = obstruction()
    return dict(signings=signs, histogram=histogram, deletions=holes,
                cycles=[cycle(m) for m in range(2, 7)],
                grids=[lattice(w, h) for w, h in ((2, 2), (4, 2), (4, 4))],
                diamonds=[lattice(2*n, 2*n, True) for n in range(1, 5)],
                **algebra(), rounding=negative_control())


def encode(record):
    fields = [json.dumps(key) + ":" + json.dumps(value, separators=(",", ":"))
              for key, value in record.items()]
    return ("{\n" + ",\n".join(fields) + "\n}\n").encode("ascii")


def accepts(candidate, expected):
    # The format has exactly one valid serialization. This also rejects
    # duplicate keys, type substitutions, extra digits and trailing bytes.
    return candidate == expected


def tamper(record, expected):
    killed = classes = 0
    for key, rows in record.items():
        if key in ("histogram", "rounding"):
            continue
        classes += 1
        changed = 0
        for row in rows if isinstance(rows[0], list) else [rows]:
            for i, original in enumerate(row):
                # Change the units digit without altering integer syntax or width.
                row[i] = original + (-1 if original < 0 else 1) * (1 if abs(original)%10 < 9 else -1)
                forged = encode(record)
                row[i] = original
                require(forged != expected and not accepts(forged, expected), key)
                killed += 1
                changed += 1
                if changed == 10:
                    break
            if changed == 10:
                break
        require(changed == 10, "undersized class")
    require(killed >= 80 and classes >= 8, "mutation coverage")
    return killed, classes


def main(args):
    record = compute()
    expected = encode(record)
    digest = hashlib.sha256(expected).hexdigest() + "  certificate.json\n"
    killed, classes = tamper(record, expected)
    if args == ["--emit"]:
        sys.stdout.buffer.write(expected)
        return
    if args == ["--write"]:
        with open(ROOT / "certificate.json", "wb") as out:
            out.write(expected)
        with open(ROOT / "certificate.sha256", "w", encoding="ascii") as out:
            out.write(digest)
    elif args:
        raise ValueError("expected --write, --emit or no arguments")
    with open(ROOT / "certificate.json", "rb") as src:
        require(accepts(src.read(), expected), "certificate mismatch")
    require((ROOT / "certificate.sha256").read_bytes() == digest.encode("ascii"), "digest mismatch")
    print(f"verified {len(record['signings'])} signings, {len(record['deletions'])} deletions, "
          f"{sum(len(record[k]) for k in ('cycles', 'grids', 'diamonds'))} graphs, "
          f"{len(record['dj3'])} algebra inputs, {killed} rejected in {classes} classes")


if __name__ == "__main__":
    main(sys.argv[1:])
