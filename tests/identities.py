"""Independent checks on public statements and exact isogeny compositions."""

from collections import Counter
from fractions import Fraction
from math import isqrt
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from elliptic.models import require


def factor_value(token):
    if token == "0":
        return 0
    result = -1 if token.startswith("-") else 1
    previous = 1
    for term in token.removeprefix("-").split("*"):
        p, k = map(int, term.split("^"))
        require(p > previous and k > 0 and all(p % i for i in range(2, isqrt(p)+1)),
                "unordered or composite factor")
        result *= p**k
        previous = p
    return result


def phi(b, x, y):
    require(x and y*y == x**3 + b*x, "isogeny domain")
    X = x + b/x
    Y = y*(1 - b/(x*x))
    require(Y*Y == X**3 - 4*b*X, "isogeny codomain")
    return X, Y


def check_triangle(row):
    n, a, b, c, scale, X, u, Y, v, t, w = map(int, row)
    x, y = Fraction(X, u), Fraction(Y, v)
    require(2*n*scale*scale == a*b and c*c == a*a+b*b, "sides")
    dx, dy = phi(4*n*n, *phi(-n*n, x, y))
    slope = (3*x*x - n*n)/(2*y)
    double = slope*slope - 2*x
    require(dx/4 == double == Fraction(t,w) and dy/8 == slope*(x-double)-y,
            "dual composition")


def test():
    counts = Counter()
    anomalies, cm, triangles, bases, fibers = [], {}, [], {}, set()
    for line in (ROOT/"certificates/elliptic.cert").read_text("ascii").splitlines():
        tag, *row = line.split()
        if tag == "cm":
            j = int(row[-3])
            require(factor_value(row[-2]) == j and factor_value(row[-1]) == j-1728,
                    "CM factorization")
            cm[int(row[0])] = j
        elif tag == "finite":
            p, N, ap, ss, anomaly, d, order = map(int, row[1:8])
            require(4*p >= ap*ap and N == p+1-ap == d*order, "finite identity")
            counts["noncyclic"] += d > 1
            counts["supersingular"] += ss
            counts["norm"] += row[-1] != "0"
            if anomaly:
                anomalies.append((row[0], p))
        elif tag == "triangle":
            check_triangle(row)
            triangles.append(int(row[0]))
        elif tag == "tate":
            fibers.add(row[7])
            require(int(row[-4])+1 == int(row[-2])+int(row[-1]), "Ogg formula")
        elif tag == "basis":
            bases[row[0]] = tuple(map(int, row[1:]))
    require(cm == {-3: 0, -4: 1728, -7: -3375, -8: 8000, -11: -32768,
                   -12: 54000, -16: 287496, -19: -884736, -27: -12288000,
                   -28: 16581375, -43: -884736000, -67: -147197952000,
                   -163: -262537412640768000}, "singular moduli")
    require(counts == dict(noncyclic=141, supersingular=101, norm=42), "finite totals")
    require(anomalies == [("11a1",5), ("37a1",53), ("37a1",127)], "anomalies")
    require(triangles == [5,6,7], "triangle areas")
    require(bases == {"37a1": (1,1), "389a1": (2,1), "5077a1": (3,1)}, "indices")
    require(fibers == set("I0 I1 I2 I5 II III IV I0* I1* I2* I3* I4* IV* III* II*".split()),
            "Kodaira coverage")
    print("Summary identities, factorizations and dual isogeny compositions verified")


if __name__ == "__main__":
    test()
