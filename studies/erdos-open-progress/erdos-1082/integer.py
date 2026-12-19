"""Independent verification by clearing denominators before every comparison."""

from math import lcm
from pathlib import Path


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def read_table(name, header, rows):
    data = Path(name).read_text(encoding="ascii").splitlines()
    require(len(data) == rows + 1 and data[0].split("\t") == header.split(), name)
    for row in data[1:]:
        cells = row.split("\t")
        require(len(cells) == len(header.split()), "field count")
        yield cells


def natural(field):
    require(field.isdecimal() and str(int(field)) == field, "invalid natural")
    return int(field)


def scaled_ratio(token, scale):
    top, bottom = map(natural, token.split("/"))
    require(bottom > 0 and (top * scale) % bottom == 0, "invalid ratio")
    return (top * scale) // bottom


def radial(n, m, j, i, base, q, b, h):
    # t = j/n, a = i/m. q,b,h are integers in units of 1/base.
    g = n - j
    require(g > 0 and 9*j < 2*g and 0 <= h <= b, "radial domain")
    require(base % (m*n) == 0 and 0 <= 4*i <= m, "radial grid")
    # Every output from this block has the same denominator s.
    factor = 4 * (m+i)**2
    s = factor * g * base
    y = factor * n * h
    e = factor * n * b
    p = factor * g * q + j * (s // n)
    first = g * (s // (4*n)) - i * (s // m)
    second = base*g*(m-i)**2 - j*(s // (4*n)) - 8*m*(m+i)*n*h
    L = max(first, second) - p
    require(L > 0, "nonpositive radial threshold")
    return s, L, p, e, y


def verify_ceiling():
    # The first three rows use fixed d and the fourth uses uniform bounds.
    specs = [(110, 110, 0, 1, 1, 9), (113, 1000, 0, 0, 1, 8),
             (217, 1000, 0, 0, 2, 16), (500, 10000, 1, 0, 0, 42)]
    rows = read_table("ceiling.tsv", "N M bias bonus Q b overrun cutoffs", 4)
    for row, spec in zip(rows, specs, strict=True):
        n, m, bias, bonus, d, count = spec
        require(tuple(map(natural, row[:4])) == spec[:4], "ceiling metadata")
        indices = list(map(natural, row[7].split(" ")))
        require(len(indices) == count, "ceiling count")
        base = lcm(n*m, n*n, 81*107)
        q = scaled_ratio(row[4], base)
        b = scaled_ratio(row[5], base)
        if d:
            require(q*n == base*(d+1), "ceiling Q")
            require(b*n*n == base*(d*(n+2)+3), "ceiling budget")
        else:
            require(81*q == base and 107*b == base, "uniform parameters")
        remaining = b
        margins = []
        previous = m
        for step, i in enumerate(indices):
            require(0 < i < previous, "ceiling cutoffs")
            previous = i
            j = step + bias
            g = n - j
            s, L, p, e, y = radial(n, m, j, i, base, q, b, remaining)
            # Numerator of R in units of 1/(2*g*s)^2.
            loss = max(0, 2*g*(p+3*e+2*y) - (2*g-9*j)*L)
            C = 4*g*g - 12*g*j - 3*j*j
            gap = C*L*L - loss*loss - 4*g*g*((6*e+y)*L + (s//m)*i*y)
            require(gap > 0, "ceiling test")
            margins.append((10**9 * gap) // (2*g*s)**2)
            remaining -= (i+bonus) * (base // (n*m))
        require(remaining < 0 and -remaining == scaled_ratio(row[6], base), "overrun")
        print("ceiling", n, count, min(margins))


def verify_dual():
    witness = [20, 19, 17, 15, 13, 11, 8, 5, 3, 1, 0]
    documented = [
        (82144, 72361, 1732, 31872, 1966),
        (77794, 69683, 1374, 30746, 3061),
        (78429, 89087, 1560, 39176, 1548),
        (79600, 110008, 1436, 47399, 1451),
        (81347, 131368, 963, 55054, 2675),
        (83714, 151700, 257, 61948, 5093),
        (93561, 169901, 115, 71278, 2504),
        (105275, 190228, 38, 82009, 31),
        (110586, 204422, 10, 88671, 3870),
        (116822, 219721, 0, 96067, 8080),
        (114485, 226635, 0, 97543, 20283),
    ]
    n = 107
    budget = n + 5
    require(sum(witness) == budget and 3*36-n == 1, "witness budget")
    h = budget
    for j, i in enumerate(witness):
        g = n-j
        s, L, p, e, y = radial(n, n, j, i, n*n*g, 2*n*g, budget*g, h*g)
        a = i*(s//n)
        require(80*y < s and L % g == 0, "witness scale")
        w = min(p+2*y, max(0, 2*(p+3*e+2*y) - (2*g-9*j)*(L//g)))
        A = L+w-y
        V = (w-y)*(p-w+y) + (p+a)*y
        # L,A have denominator s. V has denominator s^2.
        # r and G share the denominator scale below.
        scale = 8*g*g*L*s
        r = 4*g*A*(n*L-g*e) - (g*w+j*L)**2
        gap = (8*g*(g+3*j)*A + 12*g*g*e)*L + 4*g*g*V - 3*r
        require(A > 0 and V >= 0 and r >= 0 and gap > 0, "dual feasibility")
        values = tuple(num*10**6 // den for num, den in (
            (L, s), (A, s), (V, s*s), (r, scale), (gap, scale)))
        require(values == documented[j], "dual floors")
        print("dual", j, *values)
        h -= i


def verify_tails():
    specs = [(1, 80, 80, 3), (2, 157, 157, 12), (3, 234, 234, 21),
             (4, 314, 314, 23), (5, 390, 390, 29), (6, 468, 800, 72)]
    rows = read_table("tails.tsv", "d N grid steps", len(specs))
    precision = 100000
    for row, spec in zip(rows, specs, strict=True):
        d, n, grid, count = spec
        require(tuple(map(natural, row[:3])) == spec[:3], "tail metadata")
        steps = row[3].split(" ")
        require(len(steps) == count, "tail count")
        base = n*n*grid*precision
        budget = (d*(n+2)+3)*grid*precision
        h = budget
        previous = None
        for index, pair in enumerate(steps):
            radius, cost = map(natural, pair.split(","))
            require(cost > 0 and (previous is None or cost <= previous), "tail order")
            previous = cost
            j = index + int(d == 6)
            g = grid-j
            require(h >= 0 and 15*j <= 2*g, "tail domain")
            # Common denominator s for L,a,f,t,y,e,u.
            s = 4*g*base
            L = radius*(s//precision)
            a = cost*(s//precision)
            f = g*(s//grid)
            t = j*(s//grid)
            y = 4*grid*h
            e = 4*grid*budget
            u = f//4 - L - (d+1)*(s//n) - t
            C = 4*g*g - 12*g*j - 3*j*j
            require(0 < 4*L*grid*grid <= f*(grid-2*j)**2, "tail radius")
            require(2*(5*g-3*j)*(2*L-y) >= g*(s+32*y), "tail first slope")
            require((2*C-12*g*j)*(2*L-y) >= 8*g*g*(2*e+5*y), "tail second slope")
            loss = max(0, 2*g*(f//4-L-u+5*y) - (2*g-9*j)*L)
            positive = C*L*L + 16*g*g*y*y
            negative = 4*g*(2*g*e+(5*g-3*j)*y)*L + loss*loss
            require(positive > negative, "tail quadratic")
            require(6*a <= max(6*u, 16*u-f+2*y, 30*u-3*f+6*y, 48*u-6*f+12*y),
                    "tail threshold")
            h -= cost*n*n
        interior = n - 2*(n+d)//3 - 1 - count
        terminal = max(0, interior-1)*max(0, 3-d) + int(interior > 0)*max(0, 2-d)
        gap = terminal*grid*precision - h
        require(gap > 0, "tail conclusion")
        print("tail", d, count, (gap*10**9)//base)



def affine_test():
    specs = [(107,107,1,10),(211,211,2,15),(214,214,2,14),(800,10000,0,68)]
    for row, case in zip(read_table("affine.tsv","N M cutoffs",4), specs, strict=True):
        n,m,d,count = case
        require([natural(t) for t in row[:2]] == [n,m], "affine metadata")
        base = n*n*m*315*11025
        q = (d+1)*(base//n) if d else 4*(base//315)
        b = (d*(n+2)+3)*(base//(n*n)) if d else 106*(base//11025)
        h = b
        margins = []
        last = m
        for index, token in enumerate(row[2].split()):
            i = natural(token)
            require(i < last, "affine ordering")
            last = i
            j = index + int(d==0)
            g = n-j
            s,L,p,e,y = radial(n,m,j,i,base,q,b,h)
            loss = max(0, 2*g*(p+3*e+2*y) - (2*g-9*j)*L)
            lhs = (4*g*g-12*g*j-3*j*j)*L*L
            rhs = loss*loss + 2*g*g*((11*e+2*y)*L+2*(s//m)*i*y)
            require(lhs > rhs, "affine gap")
            margins.append((lhs-rhs)*10**9//(2*g*s)**2)
            h -= (i+int(d>0))*(base//(m*n))
        require(len(margins)==count and h<0, "affine conclusion")
        print("affine", n, count, min(margins), -h*10**9//base)


if __name__ == "__main__":
    verify_ceiling()
    verify_dual()
    verify_tails()
    affine_test()
