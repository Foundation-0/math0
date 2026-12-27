#!/usr/bin/env python3
"""CPU certificate producer. All proof bounds use integers or fractions."""
import os
os.environ["CUDA_VISIBLE_DEVICES"] = ""
import hashlib
import html
import json
import re
from decimal import Decimal as D, localcontext
from fractions import Fraction as Q
from math import gcd, isqrt, prod, factorial
from pathlib import Path
from itertools import combinations


def check(ok, msg):
    if not ok:
        raise RuntimeError(msg)


HERE = Path(__file__).resolve().parent
DATA = HERE / "data"
RAW, MATH = DATA / "dujella", DATA
LARGE = 196375809688292829164869970064773
K = 108 * 401 * 1201 * LARGE
S = 10**80
PRATT = {
    LARGE: (2, [2, 2, 7, 2069, 3389764028314106696901021371]),
    3389764028314106696901021371: (10, [2, 5, 66169, 16363423, 313069484569951]),
    313069484569951: (6, [2, 3, 3, 5, 5, 587, 1185195853]),
    1185195853: (2, [2, 2, 3, 3, 32922107]),
    32922107: (2, [2, 7, 2351579]),
    2351579: (2, [2, 1175789]),
    1175789: (2, [2, 2, 17, 17291]),
}


def prime(p):
    if p in PRATT:
        a, fac = PRATT[p]
        check(prod(fac) == p-1 and pow(a, p-1, p) == 1, "prime product")
        for q in set(fac):
            prime(q)
            check(gcd(pow(a, (p-1)//q, p)-1, p) == 1, "prime order")
    else:
        check(2 <= p <= 20000000 and all(p % j for j in range(2, isqrt(p)+1)), "trial prime")


def load_sources():
    paths = [RAW / n for n in ("torsquad_parsed.json", "icarm_curve_5641.html",
                               "torsquad.html", "tors.html", "rankhist.html")]
    for i in ("1_4", "5_8"):
        paths.append(MATH / ("whypeel_"+i) / ("WHY_PEEL_PAPERS_"+i+".md"))
    for stem in ("Synthetic-arithmetic-cohomology-II-", "The-strong-Birch-"):
        f, = (MATH / "dec25_tex").glob(stem+"*.tex")
        paths.append(f)
    data = {f.name: f.read_bytes() for f in paths}
    texts = [b.decode("utf-8") for b in data.values()]
    check(all(w in t for w, t in zip(("plateau", "593303/4000000", "c:spanning",
                                      "lem:additive-coefficient"), texts[5:])), "paper passages")
    return {f: hashlib.sha256(b).hexdigest() for f, b in data.items()}, texts


def plain(s):
    return html.unescape(re.sub(r"<[^>]*>", "", s)).strip()


def source_curve(src):
    rows = {plain(a): plain(b) for a, b in re.findall(r"<dt>(.*?)</dt><dd>(.*?)</dd>", src)}
    a = json.loads(rows["a-invariants"])
    cc = json.loads(rows["c-invariants"])
    pts = [tuple(map(Q, t)) for t in re.findall(r'<li><code>\(([^,]+), ([^)]+)\)', src)]
    attr = lambda key: json.loads(html.unescape(re.search('data-'+key+'="([^"]+)"', src)[1]))
    check(a == list(map(int, attr("ainvs"))) == [0]*4+[K] and
          cc == [0, -864*K] and "x<sup>3</sup> + "+str(K)+"</div>" in src, "model")
    check(pts == [tuple(map(Q, t)) for t in attr("points")] and
          len(set(pts)) == len(pts) == 18 and "Witness: 18 independent" in src, "dual points")
    check(rows["rank (lower bound)"] == "≥ 18" and rows["torsion subgroup"] == "trivial", "claim")
    match = re.search(r"\(a, b, c, d, T\) = \(([^)]+)\) of the rank-(\d+).*?curve#(\d+)", src)
    f = list(map(Q, match[1].split(",")))
    check(len(f) == 5 and match.group(2, 3) == ("4", "5569"), "specialization")
    reg = rows["regulator of witness points"]
    check(Q(reg) > 0 and "<h2>curve #5641</h2>" in src, "identity")
    return pts, dict(id=5641, a=a, c=cc, delta=int(rows["discriminant (Δ)"]),
                     conductor=int(rows["conductor (N)"]), rank_lower=18, torsion=1,
                     bad=list(map(int, rows["primes of bad reduction"].split(","))),
                     reported=[rows["Faltings height"], rows["naive height"], reg],
                     family=[int(match[3]), int(match[2]), *map(str, f)])


def local(c):
    ps = [2, 3, 401, 1201, LARGE]
    check(c["bad"] == ps and c["delta"] == -432*K*K, "discriminant")
    for p in ps:
        prime(p)
    # Tate after y -> y+2 at 2 and x -> x-3 at 3.
    check(K % 16 == 12 and [t for t in (0, 1) if (t**3+(K-4)//8) % 2 == 0] == [1], "I0*")
    check(K % 27 == 0 and (K-27) % 243 == 0 and (K-27) % 729 != 0, "III*")
    types = ["I0*", "III*", "II", "II", "II"]
    factors = [2, 3, 1, 1, 1]
    tam = [2, 2, 1, 1, 1]
    v = [8, 9, 2, 2, 2]
    f = [b+1-m for b, m in zip(v, [5, 8, 1, 1, 1])]
    for values, target in [(v, -c["delta"]), (factors, K), (f, c["conductor"])]:
        check(prod(p**e for p, e in zip(ps, values)) == target, "local product")
    return list(zip(ps, factors, v, types, f, tam))


def add(P, R, a=0, b=0):
    if P is None or R is None:
        return R if P is None else P
    x, y = P
    u, v = R
    if x == u and y == -v:
        return None
    s = (v-y)/(u-x) if u != x else (3*x*x+2*a*x+b)/(2*y)
    z = s*s-a-x-u
    return z, s*(x-z)-y


def neg(P):
    return P[0], -P[1]


def valid(P, a=0, b=0, c=K):
    x, y = P
    return y*y == ((x+a)*x+b)*x+c


def point(P):
    x, y = P
    h = max(abs(x.numerator), x.denominator)
    m = isqrt(x.denominator)
    check(valid(P) and m*m == x.denominator and m**3 == y.denominator, "affine point")
    return [str(x), str(y), h]


def pairs(points):
    rows, plus = [], {}
    for i, j in combinations(range(18), 2):
        P, R = points[i], points[j]
        U, V = add(P, R), add(P, neg(R))
        check(add(U, V) == add(P, P) and add(U, neg(V)) == add(R, R), "group law")
        rows.append([i+1, j+1, point(U), point(V)])
        plus[i, j] = U
    return rows, plus


def kummer(points):
    chosen, pivots = [], {}
    for p in range(5, 98):
        if any(p % i == 0 for i in range(2, isqrt(p)+1)) or K % p == 0:
            continue
        for r in range(p):
            if (r**3+K) % p:
                continue
            mask = 0
            for i, (x, _) in enumerate(points):
                if x.denominator % p == 0:
                    continue
                val = (x.numerator * pow(x.denominator, -1, p) - r) % p or 3*r*r
                if pow(val, (p-1)//2, p) == p-1:
                    mask |= 1 << i
            u = mask
            while u:
                k = u.bit_length()
                if k not in pivots:
                    pivots[k] = u
                    chosen.append([p, r, mask])
                    break
                u ^= pivots[k]
    check(len(pivots) == 18, "dependent columns")
    return chosen


# floor arithmetic at 360 bits. atanh residual and all lost units
# are bounded in the report. No library log is used in a proof bound.
W = 1 << 360


def log_unit(a, b):
    v = ((a-b)*W)//(a+b)
    t, s, u = v, 0, v*v >> 360
    for j in range(1, 233, 2):
        s += t//j
        t = t*u >> 360
    return 2*s


LN2 = log_unit(2, 1)


def logfix(a, b=1):
    e = a.bit_length()-b.bit_length()
    a, b = a << max(0, -e), b << max(0, e)
    if a < b:
        a *= 2
        e -= 1
    check(b <= a < 2*b and abs(e) <= 1024, "log range")
    return e*LN2+log_unit(a, b)


C = 1 << 45
STEPS = 165
BITS = 8*STEPS+360
ONE = 1 << BITS


def height(P):
    x = P[0]
    a, d = x.numerator, x.denominator
    f, g = a*(a**3-8*K*d**3), 4*d*(a**3+K*d**3)
    div = gcd(f, g)
    check(div > 0 and Q(f, g) == add(P, P)[0], "duplication")
    # After the first duplication the primitive pair is in E_0 everywhere.
    h, j = f//div, g//div
    check(gcd(h*(h**3-8*K*j**3), 4*j*(h**3+K*j**3)) == 1, "second gcd")
    m = max(abs(a), C*d)
    x, z = (a << BITS)//m, (C*d << BITS)//m
    value = logfix(m) - (logfix(div) >> 2)
    for n in range(1, STEPS+1):
        x3 = ((x*x >> BITS)*x) >> BITS
        cz3 = (((z*z >> BITS)*z >> BITS)*K) >> 135
        u = x*(x3-8*cz3) >> BITS
        v = 4*z*(x3+cz3) >> BITS
        q = max(abs(u), abs(v))
        check(ONE < 5*q and q <= 6*ONE, "archimedean norm")
        value += logfix(q, ONE) >> (2*n)
        x, z = (u << BITS)//q, (v << BITS)//q
    return Q(value, W)


def entry(h):
    z = h*S
    a = z.numerator//z.denominator
    check(a < z-Q(S, 1 << 325) and z+Q(S, 1 << 325) < a+1, "height floor")
    return a


def gram(points, sums):
    check(C**3 < 5*K and 4*K < C**3, "scaling")
    heights = [height(t) for t in points]
    H = [[0]*18 for _ in points]
    for i, h in enumerate(heights):
        H[i][i] = entry(h)
    for (i, j), pt in sums.items():
        H[i][j] = H[j][i] = entry((height(pt)-heights[i]-heights[j])/2)
    return H


def positive_det(H, shift=0, sign=1):
    # Bareiss, with Sylvester's criterion. Return zero on any failed pivot.
    A = [[sign*x+(shift if i == j else 0) for j, x in enumerate(row)] for i, row in enumerate(H)]
    last = 1
    for k, row in enumerate(A):
        t = row[k]
        if t <= 0:
            return 0
        for r in A[k+1:]:
            for j in range(k+1, len(A)):
                r[j], rem = divmod(r[j]*t-r[k]*row[j], last)
                check(not rem, "Bareiss exact division")
        last = t
    return last


def floorq(t):
    return t.numerator//t.denominator


def spectral(H):
    lo = positive_det(H, -18)
    hi = positive_det(H, 18)
    check(0 < lo < hi, "Gram positivity")
    def endpoint(sign):
        a, b = -1000000, 1000000
        while b-a > 1:
            m = (a+b)//2
            if positive_det(H, -m*(S//1000)-18, sign):
                a = m
            else:
                b = m
        check(positive_det(H, -a*(S//1000)-18, sign) and
              not positive_det(H, -b*(S//1000)+18, sign), "eigen endpoint")
        return a
    return Q(lo, S**18), Q(hi, S**18), [endpoint(1), -endpoint(-1)]


def sixth(n):
    a, b = 0, 1 << ((n.bit_length()+5)//6)
    while b-a > 1:
        t = (a+b)//2
        if t**6 <= n:
            a = t
        else:
            b = t
    return a


def period():
    # Positive half-integral. 1/sqrt(1+t^m) by expansion about 2.
    s = 0
    for m, mult in ((3, 1), (6, 2)):
        term = Q(mult)
        for n in range(320):
            s += floorq(W*term)
            term *= Q((2*n+1)*m, 4*(m*(n+1)+1))
    root = sixth(8*K*W**6)
    lo, hi = Q(3*s, 2*(root+1)), Q(3*(s+640+6*(W >> 320)), 2*root)
    check(0 < lo < hi and floorq(lo*S) == floorq(hi*S), "period interval")
    return lo, hi


def decimal_sanity(o, reports):
    with localcontext() as ctx:
        ctx.prec = 100
        pi = D("3.141592653589793238462643383279502884197169399375105820974944592307816406286208998628034825342117068")
        a, b = D(1), (2-D(3).sqrt()).sqrt()/2
        for _ in range(10):
            a, b = (a+b)/2, (a*b).sqrt()
        w = pi / (D(K)**(D(1)/6) * D(3).sqrt().sqrt() * a)
        check(int(w*S) == floorq(o*S), "AGM")
        falt = -(w*w/(2*D(3).sqrt())).ln()/2
        naive = D((864*K)**2).ln()
        check([str(t.quantize(D("0.0001"))) for t in (falt, naive)] == reports[:2], "height metadata")


class Quad:
    """a+b sqrt(d), with d supplied by the example."""
    def __init__(self, d, a, b=0):
        self.d, self.a, self.b = d, Q(a), Q(b)

    def lift(self, x):
        v = x if isinstance(x, Quad) else Quad(self.d, x)
        check(v.d == self.d, "different fields")
        return v

    def __eq__(self, other):
        x = self.lift(other)
        return self.a == x.a and self.b == x.b

    def __add__(self, other):
        x = self.lift(other)
        return Quad(self.d, self.a+x.a, self.b+x.b)

    __radd__ = __add__

    def __neg__(self):
        return Quad(self.d, -self.a, -self.b)

    def __sub__(self, x):
        return self + (-x)

    def __rsub__(self, x):
        return -self+x

    def __mul__(self, other):
        x = self.lift(other)
        return Quad(self.d, self.a*x.a+self.d*self.b*x.b, self.a*x.b+self.b*x.a)

    __rmul__ = __mul__

    def bar(self):
        return Quad(self.d, self.a, -self.b)

    def __truediv__(self, other):
        x = self.lift(other)
        n = x.a*x.a-x.d*x.b*x.b
        check(n != 0, "field inverse")
        return self*x.bar()*Q(1, n)


def reductions(d, a, b, c, primes, target):
    counts = []
    for p in primes:
        prime(p)
        check(pow(d, (p-1)//2, p) == 1, "nonsplit")
        disc = a*a*b*b-4*b**3-4*a**3*c-27*c*c+18*a*b*c
        check(disc % p, "singular fiber")
        order = 1
        for x in range(p):
            h = pow(((x+a)*x+b)*x+c, (p-1)//2, p)
            order += 0 if h == p-1 else 1+h
        counts.append(order)
    u, v = primes
    check(gcd(*counts) == target and counts[0] % v and counts[1] % u, "torsion upper")
    return counts


def twist(points):
    zeta = Quad(-3, Q(-1, 2), Q(1, 2))
    s = Quad(-3, 0, 1)
    check(zeta*zeta+zeta+1 == 0, "CM")
    images = []
    for x, y in points:
        A = zeta*x, Quad(-3, y)
        B = tuple(t.bar() for t in A)
        check(valid(A) and add(A, B) == (Quad(-3, x), Quad(-3, -y)), "trace")
        u, v = add(A, neg(B))
        check(u.bar() == u and v.bar() == -v, "minus space")
        X, Y = -3*u.a, 9*v.b
        check(valid((X, Y), c=-27*K) and (X, Y) ==
              ((x**3+4*K)/x**2, y*(x**3-8*K)/x**3), "twist")
        check((Quad(-3, X)/(-3), Quad(-3, Y)/(-3*s)) == (u, v), "twist inverse")
        images.append([str(X), str(Y)])
    return dict(d=-3, split=reductions(-3, 0, 0, K, (7, 31), 1),
                twist_points=images, lower=2*len(images), torsion=1)


def subgroup(a, b, c, gens):
    L = [None]
    for P, n in gens:
        check(valid(P, a, b, c), "torsion input")
        block = [None]
        for _ in range(1, n):
            R = add(block[-1], P, a, b)
            check(R is not None and valid(R, a, b, c), "early zero")
            block.append(R)
        check(add(block[-1], P, a, b) is None, "order")
        out = []
        for U in L:
            for V in block:
                R = add(U, V, a, b)
                check(R not in out, "cyclic intersection")
                out.append(R)
        L = out
    return len(L)


def examples():
    specs = [
        (8, 1680281, 49, 256, 0, -8, -24, None, (5, 7)),
        (12, 5, 48457, 269485056, 0, -36936, -2400840, None, (11, 29)),
        (2, 5, 0, -1, 0, 0, 0, (1, 0, 0, 0, 2), (11, 19)),
        (6, 17, -23, 128, 0, 8, 8, (Q(23, 2), Q(1, 2), 0, 0, 2), (13, 19)),
        (10, -95, -2327, 1368576, 0, 1056, 5280, (Q(2327, 2), Q(25, 2), 0, 0, 2), (13, 37)),
        (3, -3, 0, 0, 16, 0, 4, (-4, 0, 0, 4, 3), (7, 13))]
    out = []
    for n, d, a, b, c, x, y, extra, ps in specs:
        check(d < 0 or isqrt(d)**2 != d, "square field")
        gens = [((Quad(d, x), Quad(d, y)), n)]
        if extra:
            u, v, w, z, m = extra
            gens.append(((Quad(d, u, v), Quad(d, w, z)), m))
        t = subgroup(a, b, c, gens)
        out.append([t//n, n, d, t, *reductions(d, a, b, c, ps, t)])
    return out


def descent():
    # Test dual composition on the congruent-number example for 5.
    def phi(P, b):
        x, y = P
        return x+b/x, y*(b-x*x)/(x*x)
    P = Q(25, 4), Q(75, 8)
    R = phi(P, -25)
    u, v = phi(R, 100)
    check(valid(P, 0, -25, 0) and valid(R, 0, 100, 0) and
          (u/4, v/8) == add(P, P, 0, -25), "dual")
    # For n=2, E has ±1,±2. On the dual the positive candidate 2 fails locally.
    check(all(valid((x, 0), 0, -4, 0) for x in (0, 2, -2)), "torsion descent")
    mods = {(2*i**4+8*j**4) % 16 for i in range(16) for j in range(16) if (i | j) & 1}
    check(not mods & {i*i % 16 for i in range(16)}, "local cover")
    def tower(r, es):
        return [m*r+sum(min(m, e) for e in es) for m in range(6)]
    A, B = tower(2, []), tower(0, [4, 4])
    check(A[:5] == B[:5] and A[5] != B[5] == B[4], "tower distinction")
    return dict(phi=list(map(str, R)), excluded=sorted(mods), sizes=[4, 1], towers=[A, B])


def factors(x):
    n = abs(x)
    check(n > 1 or x == -1, "proper field")
    f = []
    p = 2
    while p*p <= n:
        if not n % p:
            n //= p
            check(n % p != 0, "square factor")
            f.append(p)
        p += 1
    return f + ([n] if n != 1 else [])


def records(texts):
    raw = json.loads(texts[0])
    quad, rat, hist = texts[2:5]
    base = {(1, i) for i in range(1, 11)} | {(1, 12)} | {(2, 2*i) for i in range(1, 5)}
    alltypes = base | {(1, j) for j in (11, 13, 14, 15, 16, 18)} | {(2, 10), (2, 12),
                                                                  (3, 3), (3, 6), (4, 4)}
    def table(s):
        for line in s.split("<pre>")[1].split("</pre>")[0].splitlines():
            clean = plain(line).replace("×", "x")
            m = re.fullmatch(r"(0|Z/\d+Z(?:\s+x\s+Z/\d+Z)?)\s+(\d+)\s+(.*)", clean)
            if m:
                L = list(map(int, re.findall(r"Z/(\d+)", m[1])))
                yield m[1], tuple(([1, 1]+L)[-2:]), int(m[2]), m[3]
    rq = {t: n for _, t, n, _ in table(rat)}
    check(set(rq) == base and rq[1, 1] == 32 and "rank ≥ 32" in plain(hist), "rational records")
    subs = dict(re.findall(r"\bd(\d+) = (-?\d+)", plain(quad)))
    check(subs == raw["d_subscripts"] and set(subs) == {"20", "38"}, "subscripts")
    def resolve(d):
        val = subs.get(d[1:]) if d.startswith("d") else d
        if val is None:
            return None
        f = factors(int(val))
        check(prod(f) == abs(int(val)), "radicand factorization")
        return int(val)
    rows, seen, gaps = [], set(), []
    for (name, t, n, rest), js in zip(table(quad), raw["records"], strict=True):
        m = re.fullmatch(r"(?:\((\d+)\)\s+)?(d?-?\d+)(?:\s+\((d\d+)\))?\s+(\[.*)", rest)
        check(m is not None, "table syntax")
        high = int(m[1]) if m[1] else None
        check((name, n, high, m[2]) == tuple(js[k] for k in
              ("torsion", "rank_lower_bound", "rank_conditional_parity", "disc_d")), "JSON disagreement")
        refs = [r.replace(" ", "") for r in re.findall(r"\[([^]]+)\]", m[4])]
        check(all(k in raw["references"] for r in refs for k in r.split(",")), "missing reference")
        d = resolve(m[2])
        a, b = t
        check(b % a == 0 and (a < 3 or d == {3: -3, 4: -1}[a]), "Weil restriction")
        alt = m[3] or (m[2] if high else None)
        e = resolve(alt) if alt else None
        two = int(a % 2 == 0)+int(b % 2 == 0)
        if high:
            check(n % 2 == 0 and high == n+1, "gap")
            gaps.append([name, n, high, two, high+two])
        rows.append([name, a*b, b, two, rq.get(t), n, high, m[2], d, alt, e, refs])
        seen.add(t)
    check(seen == alltypes and len(rows) == raw["n_torsion_structures"] == 26 and len(gaps) == 4,
          "classification")
    check("root number -1" in raw["references"]["CLR"] and not any("CLR" in r[-1] for r in rows)
          and rows[21][-1] == ["He,Vo"] and rows[23][-1] == ["Be", "Be,Vo"], "2026 sources")
    return rows, gaps


def corner389():
    def dup(a, d):
        return (a**4+4*a*a*d*d-2*a*d**3+3*d**4, d*(4*a**3+4*a*a*d-8*a*d*d+d**3))
    box = [(324, 360), (468, 520), (677, 740)]
    for x, (l, h) in zip((0, 1, -1), box):
        a, d = dup(*dup(x, 1))
        check(gcd(a, d) == 1 and
              1000*(logfix(3*a*a+4*d*d, 3)-W//2**320) > 32*l*W and
              1000*(3*logfix(max(a, d))+logfix(17)+W//2**318) < 48*h*W, "389 interval")
    check(all(h < sum(a for a, _ in box)-l for l, h in box), "triangle")
    x, y, z = [Q(l, 1000) for l, _ in box]
    gram_min = x*y-(x+y-z)**2/4
    cheap = Q(147, 1000)
    upper = 389/(4*Q("3.14")**2*Q("2.71")*Q("4.4")*cheap)
    check(gram_min == Q(593303, 4000000) > cheap and 4 < upper < 9, "389 bound")
    return [str(gram_min), str(upper)]


def gate(U, D0, index=1, torsion=1):
    return min(U, D0, index, torsion) > 0 and U*index**2*torsion**2 < 9*D0


def stress(H, c):
    lo, hi, eig = spectral(H)
    check(eig == [721, 105112], "spectral enclosure")
    wd, wu = period()
    decimal_sanity(wd, c["reported"])
    for omega in (wd, wu):
        scaled = omega**4/12
        f = -Q(logfix(scaled.numerator, scaled.denominator), 4*W)
        g = Q(logfix((864*K)**2), W)
        for est, value in zip([f, g], c["reported"][:2]):
            check(abs(est-Q(value))+Q(1, 2**320) < Q(1, 20000), "metadata rounding")
    target = c["reported"][2]
    unit = Q(1, 10**len(target.split(".")[1]))
    check(Q(target)-unit/2 < lo < hi < Q(target)+unit/2, "regulator rounding")
    for j, drops in ((1, True), (2, False)):
        changed = [row[:] for row in H]
        changed[0][j] += S//10**6
        changed[j][0] += S//10**6
        check((positive_det(changed, 18) < lo*S**18) if drops else
              (positive_det(changed, -18) > hi*S**18), "signed perturbation")
    dl, du = 4*lo*wd, 4*hi*wu
    check(floorq(lo*10**55) == floorq(hi*10**55) and
          floorq(9*dl) == floorq(9*du) and floorq(dl) == floorq(du), "projections")
    N = c["conductor"]
    root = isqrt(N)
    A = (Q(root*7, 44), Q((root+1)*25, 157))
    G = (N/(4*Q(22, 7)**2*Q("2.719")*2**16), N/(4*Q("3.14")**2*Q("2.71")*2**16))
    first = Q(2*88**18, 9*factorial(18))
    check(A[0] > Q("2.719")**88 and first > 23*9*du, "first Mellin term")
    bits = []
    for lower, upper in [A, G]:
        for m in (9, 8, 1):
            b = floorq(lower/(m*du)).bit_length()
            check(2**(b-1)*m*du < lower and upper < 2**b*m*dl, "bit boundary")
            bits.append(b)
    demand = []
    for t in (1, 10, 53, 80, 128, 240):
        b = t
        while (1+Q(18000, 721 << b))**18 >= 1+Q(1, 1 << t):
            b += 1
        demand.append([t, b])
    return dict(gram_floor_80=H, eigen_milli=eig, regulator_floor_55=floorq(lo*10**55),
                period_floor_80=floorq(wd*S), predicted_unit_floor=floorq(dl),
                threshold_floor=floorq(9*dl), analytic_bits=bits, entry_bits=demand,
                first_term_lower=str(first), corner389=corner389())


def controls(p, c, H):
    def reject_point():
        point((p[0][0], p[0][1]+1))
    def reject_order():
        subgroup(49, 256, 0, [((Q(-8), Q(-24)), 4)])
    def reject_gram():
        T = [row[:] for row in H]
        T[0][0] = -1
        check(positive_det(T, -18), "indefinite")
    def reject_twist():
        x, y = p[0]
        check(valid(((x**3+4*K)/x**2, y*(x**3-8*K)/x**3), c=27*K), "sign")
    data = json.loads((HERE/"EXTRA_WITNESSES.json").read_bytes())
    data["certificates"][0][0][1] += 1
    data["gaps"][0]["local"][0][0] = [[], []]
    bad = {
        "primality": lambda: certify_primes(data["certificates"][0], data["bad"][-2]),
        "local_image": lambda: gap_audit(data),
        "point": reject_point, "duplicate": lambda: kummer(p[:-1]+[p[0]]),
        "order": reject_order, "twist": reject_twist, "gram": reject_gram,
        "discriminant": lambda: local(dict(c, delta=c["delta"]+1)),
        "conductor": lambda: local(dict(c, conductor=c["conductor"]//2)),
        "field": lambda: factors(250),
        "boundary": lambda: check(gate(9, 1), "equality"),
        "index": lambda: check(gate(1, 1, 3), "index"),
        "torsion": lambda: check(gate(3, 1, 1, 2), "torsion")}
    check(gate(8, 1), "positive control")
    for label, fn in bad.items():
        try:
            fn()
        except RuntimeError:
            continue
        raise RuntimeError("tampering accepted: "+label)
    return sorted(bad)


def certify_primes(chain, start):
    # Elliptic primality certificate. All finite divisions must be units modulo n.
    def times(P, k):
        def plus(U, V):
            if U is None or V is None:
                return V if U is None else U
            x, y = U
            r, s = V
            if x == r and (s+y) % n == 0:
                return None
            num, den = (3*x*x+a, 2*y) if U == V else (s-y, r-x)
            check(gcd(den, n) == 1, "nonunit addition")
            m = num*pow(den, -1, n) % n
            z = (m*m-x-r) % n
            return z, (m*(x-z)-y) % n
        R = None
        for digit in bin(k)[2:]:
            R = plus(R, R)
            if digit == "1":
                R = plus(R, P)
        return R

    want = start
    for n, t, s, a, (x, y) in chain:
        b = (y*y-x**3-a*x) % n
        check(n == want and s > 0 and gcd(6*(4*a**3+27*b*b), n) == 1, "ECPP model")
        q, rem = divmod(n+1-t, s)
        check(not rem and q > (isqrt(isqrt(n))+2)**2, "Hasse cutoff")
        R = times((x, y), s)
        check(R is not None and times(R, q) is None, "order witness")
        want = q
    if want == 68097955361488747:
        p = 332162463839
        check(all(p % j for j in range(2, isqrt(p)+1)), "leaf")
        check(p*p > want and (want-1) % p == 0 and pow(2, want-1, want) == 1 and
              gcd(pow(2, (want-1)//p, want)-1, want) == 1, "leaf order")
    else:
        check(want == 560368591693 and all(want % j for j in range(2, isqrt(want)+1)), "leaf trial")


def extra_basis(A, B, C0, xy):
    P = [tuple(map(Q, pt)) for pt in xy]
    check(all(valid(pt, A, B, C0) for pt in P), "extra equation")
    disc = A*A*B*B-4*B**3-4*A**3*C0-27*C0**2+18*A*B*C0
    basis, masks = {}, []
    for p in range(5, 270):
        if not disc % p or any(p % i == 0 for i in range(2, isqrt(p)+1)):
            continue
        for r in range(p):
            if (r**3+A*r*r+B*r+C0) % p:
                continue
            vals = [x.numerator*x.denominator-r*x.denominator**2 for x, _ in P]
            if any(v % p == 0 for v in vals):
                continue
            row = sum(1 << i for i, z in enumerate(vals) if pow(z, (p-1)//2, p) == p-1)
            k = row
            while k:
                j = k.bit_length()
                if j not in basis:
                    basis[j] = k
                    masks.append([p, r, row])
                    break
                k ^= basis[j]
            if len(basis) == len(P):
                return masks
    raise RuntimeError("insufficient rank")


def squareclass(x, p):
    check(x != 0, "zero class")
    bit = 0
    while x % p == 0:
        bit ^= 1
        x //= p
    if p == 2:
        return 4*bit+(x % 8)//2
    return 2*bit+int(pow(x, (p-1)//2, p) == p-1)


def local_image(a, b, p, tests):
    codes = {0, squareclass(b, p)}
    for x in tests:
        f = x*(x*x+a*x+b)
        check(not f or not squareclass(f, p), "local nonsquare")
        u = squareclass(x, p)
        codes |= {j ^ u for j in codes}
    return codes


def paired_descent(a, b, support, witnesses):
    models = [(a, b), (-2*a, a*a-4*b)]
    residual = 2*abs(b*(a*a-4*b))
    check(residual > 0 and support == sorted(set(support)), "bad set")
    equations = [[], []]
    sizes = []
    for p, checks in zip(support, witnesses, strict=True):
        if p == 61056459470068873:
            fac = [2, 2, 2, 3, 17, 15787, 16729, 566633]
            check(prod(fac) == p-1 and pow(5, p-1, p) == 1, "support prime")
            for r in fac:
                prime(r)
                check(pow(5, (p-1)//r, p) != 1, "Lucas")
        else:
            check(2 <= p <= 117291869 and all(p % t for t in range(2, isqrt(p)+1)), "bad prime")
        while residual % p == 0:
            residual //= p
        dim = 3 if p == 2 else 2
        images = [local_image(*m, p, z) for m, z in zip(models, checks, strict=True)]
        check(len(images[0])*len(images[1]) == 2**dim, "incomplete local images")
        sizes.append(len(images[0]).bit_length()-1)
        col = [squareclass(q, p) for q in [-1]+support]
        for i, image in enumerate(images):
            for mask in range(1, 2**dim):
                if all((mask & k).bit_count() % 2 == 0 for k in image):
                    equations[i].append(sum(((mask & k).bit_count() % 2) << j for j, k in enumerate(col)))
    check(residual == 1, "missing prime")
    ranks = []
    for i, (u, v) in enumerate(models):
        real = int(v < 0 or (u > 0 and u*u > 4*v))
        if i == 0:
            sizes.append(real)
        pivots = {}
        for row in equations[i]+[1-real]:
            while row:
                r = row.bit_length()
                if r not in pivots:
                    pivots[r] = row
                    break
                row ^= pivots[r]
        ranks.append(1+len(support)-len(pivots))
    check(sum(sizes)-len(sizes) == ranks[0]-ranks[1], "Cassels product")
    return [ranks, sizes]


def gap_audit(db):
    records_out = []
    for idx, item in enumerate(db["gaps"]):
        A, B, C0, raw = item["model"]
        points = [tuple(map(Q, t)) for t in raw]
        check(all(valid(P, A, B, C0) for P in points), "record witness")
        t = item["shift"]
        u, v = 33661279586, 5418397845
        if idx == 0:
            d = -13080202451791728142732419552620039421
            check(points[-1] == (t, 0) and len(points) == 23, "rational kernel")
            a, b = A+3*t, B+2*A*t+3*t*t
            z, rem = divmod(a*a-4*b, d)
            check(not rem and isqrt(z)**2 == z > 0, "splitting field")
            ta, tb, count, primes = a, b, 4, (53, 73)
        else:
            d = 23527693330602837355
            check(len(points) == 12 and points[-1] == (t-u*u, 0) and
                  add(points[-2], points[-2], A, B) == (t, 0), "rational torsion")
            check(all(x**3+A*x*x+B*x+C0 == 0 for x in (t, t-u*u, t-v*v)), "Legendre")
            a, b = u*u-2*v*v, v*v*(v*v-u*u)
            ta, tb, count, primes = -2*a, a*a-4*b, 8, (53, 113)
            h = Quad(d, 0, 3)
            x = u*u+2*u*v+2*u*h
            check(h*h == v*(u+v) and subgroup(ta, tb, 0, [((x, 2*x*h), 8)]) == 8, "halving")
        counts = reductions(d, ta, tb, 0, primes, count)
        rows = []
        for p, r in item["roots"]:
            prime(p)
            check((r**3+A*r*r+B*r+C0) % p == 0 and
                  (B*B*A*A-4*B**3-4*A**3*C0-27*C0**2+18*A*B*C0) % p, "gap root")
            row = []
            for x, _ in points:
                w = (x.numerator-r*x.denominator)*x.denominator if x.denominator % p else 1
                row.append(int(pow(w if w % p else 3*r*r+2*A*r+B, (p-1)//2, p) == p-1))
            rows.append(row)
        n = len(points)
        check(len(rows) == n, "dimensions")
        for j in range(n):
            l = next((i for i in range(j, n) if rows[i][j]), None)
            check(l is not None, "record independence")
            rows[j], rows[l] = rows[l], rows[j]
            for i in range(j+1, n):
                if rows[i][j]:
                    rows[i] = [x ^ y for x, y in zip(rows[i], rows[j])]
        result = [paired_descent(a*m, b*m*m, item["support"], ab)
                  for m, ab in zip([1, d], item["local"], strict=True)]
        check([sum(row[0]) % 2 for row in result] == [0, 1], "Selmer parity")
        check(sum(result[0][0])-2 == n-idx-1, "rational upper rank")
        records_out.append([d, n-idx-1, count, counts, result])
    return records_out


def extra():
    source = HERE / "EXTRA_WITNESSES.json"
    data = json.loads(source.read_bytes())
    models, ps = data["models"], data["bad"]
    masks = [extra_basis(*m) for m in models]
    check(list(map(len, masks)) == [6, 4, 6, 4, 5, 5, 32], "witness counts")
    def short(m):
        a, b, c, _ = m
        check(c > 0 and isqrt(c)**2 == c and b*b == 4*a*c, "3-division")
        T = (Q(0), Q(isqrt(c)))
        check(add(T, T, a, b) == neg(T), "flex")
        return b-Q(a*a, 3), c-Q(a*b, 3)+Q(2*a**3, 27)
    orders = []
    for j, primes in enumerate([(13, 19), (7, 43), (61, 97)]):
        m = models[2*j]
        a, b = short(m)
        check(short(models[2*j+1]) == (9*a, -27*b), "Hesse twist")
        orders.append(reductions(-3, *m[:3], primes, 9))
    A, B, C0, base = models[0]
    R = (Q(-72267437088), Q(28326549880798092))
    total = (Q(0), Q(isqrt(C0)))
    for j in (2, -4, -5, 6):
        x, y = map(Q, base[abs(j)-1])
        total = add(total, (x, y if j > 0 else -y), A, B)
    check(valid(R, A, B, C0) and add(add(R, R, A, B), R, A, B) == total, "index three")
    A, B, C0, _ = models[-1]
    check(A == 1 and B % 16 == C0 % 64 == 0, "long model")
    c4, c6 = 1-3*B, -1+9*B//2-27*C0//2
    a, b = -27*c4, -54*c6
    D0 = -10*a*b*(b*b*91**3+a**3*8100)
    check(D0 > 0 and len(str(D0)) == 411 and isqrt(D0)**2 != D0, "twist parameter")
    X, Y = Q(-91*b*D0, 10*a), Q(D0**2, 100*a*a)
    T = [(X, Y), (X/9, Y/27)]
    check(all(valid(P, 0, a*D0**2, b*D0**3) for P in T), "Mestre specialization")
    for p, r, expected in [(61, 15, [60, 1]), (47, 37, [1, 46])]:
        check((r**3+a*r+b) % p == 0 and (4*a**3+27*b*b)*D0 % p and
              [pow((x.numerator*pow(x.denominator, -1, p)-D0*r) % p, (p-1)//2, p)
               for x, _ in T] == expected, "twist independence")
    split = reductions(D0, 0, a, b, (19, 47), 1)
    for p in ps[:-2]:
        prime(p)
    for cert, n in zip(data["certificates"], ps[-2:], strict=True):
        certify_primes(cert, n)
    vals = [14, 9, 6, 4, 2, 2, 2, 2, 3, 5, 2, 2, 2, 1, 1]
    check(ps == sorted(set(ps)) and c4**3-c6**2 ==
          1728*prod(p**v for p, v in zip(ps, vals, strict=True)), "CLR discriminant")
    check(a % 25 == b % 125 == 0 and b % 121 == 0 and b % 1331 and a % 121 == 0, "additive")
    M = D0
    signs = []
    for p in ps:
        u = D0
        while u % p == 0:
            u //= p
            M //= p
        if p in (5, 11):
            w = z = 1 if p == 5 else -1
        elif p == 2:
            check((-c6) % 8 == 1 and u % 8 == 5 and D0 == 256*u, "dyadic class")
            w, z = -1, 1
        else:
            check(c4 % p and (D0//u == 1 or D0//u == 3**12), "multiplicative")
            w = -1 if pow(-c6, (p-1)//2, p) == 1 else 1
            z = w if pow(u, (p-1)//2, p) == 1 else -w
        signs.append([w, z])
    check(M % 4 == 1 and D0 == M*2**8*3**12*5**15*11**8, "outside support")
    roots = [-prod(t[i] for t in signs) for i in (0, 1)]
    check(roots == [1, -1], "root numbers")
    return dict(index_witness=list(map(int, R)), parity=gap_audit(data), sha256=hashlib.sha256(source.read_bytes()).hexdigest(), characters=masks,
                split_counts=orders+[split], D=D0, local_signs=signs, signs=roots,
                lower=[10, 10, 10, 34])


def main():
    hashes, texts = load_sources()
    P, c = source_curve(texts[1])
    loc = local(c)
    pts = [point(t) for t in P]
    pairs_list, sums = pairs(P)
    witnesses = kummer(P)
    rows, gaps = records(texts)
    matrix = gram(P, sums)
    output = dict(supplement=extra(), inputs=hashes, curve=c, local=loc, points=pts, pairs=pairs_list,
                  square_classes=witnesses, cm=twist(P), bounds=stress(matrix, c),
                  records=rows, gaps=gaps, toys=examples(), descent=descent(),
                  rejected=controls(P, c, matrix))
    print(json.dumps(output, sort_keys=True, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
