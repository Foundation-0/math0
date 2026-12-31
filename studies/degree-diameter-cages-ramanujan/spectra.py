"""Exact integer polynomials, coefficients low to high. No numerical eigensolver."""
from collections import Counter
from fractions import Fraction
from math import comb, gcd
from graph_core import digest, need, ratio


def trim(p):
    while p and not p[-1]:
        p.pop()
    return p


def mul(p, q):
    out = [0]*(len(p)+len(q)-1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                out[i+j] += a*b
    return out


def product(factors):
    p = [1]
    for f, m in factors:
        for _ in range(m):
            p = mul(p, f)
    return p


def derivative(p):
    return [i*p[i] for i in range(1, len(p))]


def primitive(p):
    g = gcd(*p)
    return [v//g for v in p]


def sturm(p):
    """Positive rescalings of the signed Q[x] remainder sequence."""
    seq = [primitive(p), primitive(derivative(p))]
    while len(seq[-1]) > 1:
        a, b = seq[-2][:], seq[-1]
        while len(a) >= len(b):
            scale = abs(b[-1])
            c = a[-1] if b[-1] > 0 else -a[-1]
            j = len(a)-len(b)
            a = [v*scale for v in a]
            for i, v in enumerate(b):
                a[i+j] -= c*v
            trim(a)
        need(a, "factor is not square-free")
        seq.append(primitive([-v for v in a]))
    return seq


def sign(x):
    return (x > 0) - (x < 0)


def radical_sign(p, q, side):
    """Sign at side*sqrt(q), by comparing integer squares with signs retained."""
    a, b = 0, 0
    for c in reversed(p):
        a, b = c+q*b, a
    b *= side
    if a*b >= 0:
        return sign(a+b)
    return sign(a)*sign(a*a-q*b*b)


def rat_sign(p, a, b):
    s, den = p[-1], 1
    for i in range(len(p)-2, -1, -1):
        den *= b
        s = a*s+den*p[i]
    return sign(s)


def var(signs):
    nonzero = [x for x in signs if x]
    return sum(x != y for x, y in zip(nonzero, nonzero[1:]))


def vinf(seq, side):
    return var(sign(p[-1])*side**(len(p)-1) for p in seq)


def tails(seq, q):
    vm, vp = vinf(seq, -1), vinf(seq, 1)
    lo = [radical_sign(p, q, -1) for p in seq]
    hi = [radical_sign(p, q, 1) for p in seq]
    # At a simple root the zero-skipping variation is right-continuous.
    return dict(variations=[vm, var(lo), var(hi), vp],
                strict=[vm-var(lo)-int(lo[0] == 0), var(hi)-vp],
                boundary=[int(lo[0] == 0), int(hi[0] == 0)])


def largest(seq, d, bits=20):
    """Dyadic enclosure of the largest real root in [-d,d]."""
    if len(seq[0]) == 2:
        return [Fraction(-seq[0][0], seq[0][1])]*2
    den = 1 << bits
    lo, hi, vp = -d*den, d*den, vinf(seq, 1)
    while hi-lo > 1:
        mid = (hi+lo)//2
        if var(rat_sign(p, mid, den) for p in seq) > vp:
            lo = mid
        else:
            hi = mid
    if rat_sign(seq[0], hi, den) == 0:
        lo = hi
    return [Fraction(lo, den), Fraction(hi, den)]


def newton(traces):
    """[tr I,...,tr A^n] -> det(xI-A)."""
    p = [1]
    for k in range(1, len(traces)):
        c = -sum(p[k-j]*traces[j] for j in range(1, k+1))
        need(c % k == 0, "nonintegral Newton coefficient")
        p.append(c//k)
    return p[::-1]


def power_sums(p, length):
    n = len(p)-1
    s = [n]
    for k in range(1, length+1):
        val = k*p[n-k] if k <= n else 0
        s.append(-val-sum(p[n-i]*s[k-i] for i in range(1, min(k, n+1))))
    return s


def signed_poly(b):
    """det(xI - [0 B; B^T 0]) using powers of BB^T."""
    n = len(b)
    gram = [[sum(x*y for x, y in zip(r,s)) for r in b] for s in b]
    rows = gram
    tr = [n]
    for k in range(n):
        tr.append(sum(rows[i][i] for i in range(n)))
        if k+1 < n:
            rows = [[sum(x*y for x, y in zip(r,s)) for r in rows] for s in gram]
    return [x for c in newton(tr) for x in (c, 0)][:-1]


def moments(adj, length, representatives):
    """Sum closed walk counts over all vertices, or proven symmetry orbits."""
    n = len(adj)
    out = [n]+[0]*length
    need(sum(m for _, m in representatives) == n, "orbit sizes")
    if len(representatives) == n:
        # Pack exact walk columns with enough headroom that a carry is
        # impossible even if every length-t walk has the same endpoint.
        width = (max(map(len, adj))**length).bit_length()
        mask = (1 << width)-1
        for first in range(0,n,128):
            stop = min(first+128,n)
            v = [0]*n
            for j in range(first,stop):
                v[j] = 1 << ((j-first)*width)
            for k in range(1,length+1):
                v = [sum(v[j] for j in row) for row in adj]
                out[k] += sum((v[j] >> ((j-first)*width)) & mask for j in range(first,stop))
        return out
    for s, weight in representatives:
        v = [0]*n
        v[s] = 1
        for k in range(1, length+1):
            v = [sum(v[j] for j in row) for row in adj]
            out[k] += weight*v[s]
    return out


def check_moments(factors, adj, representatives):
    # If 2r < n, moments through 2r imply tr(P(A)^2)=0 for P the
    # product without multiplicities. Vandermonde fixes the multiplicities.
    r = sum(len(p)-1 for p, _ in factors)
    length = min(len(adj), 2*r)
    tr = moments(adj, length, representatives)
    expected = [0]*(length+1)
    for p, m in factors:
        for j, v in enumerate(power_sums(p, length)):
            expected[j] += m*v
    need(tr == expected, "characteristic polynomial does not match actual walks")
    return tr


def hashimoto_factor(p, b):
    # x^r p(x + b/x), r=deg p.
    r = len(p)-1
    h = [0]*(2*r+1)
    for i, c in enumerate(p):
        for j in range(i+1):
            h[r+i-2*j] += c*comb(i, j)*b**j
    return h


def hashimoto(adj, factors, d):
    n = len(adj)
    m = n*d//2
    fac = [[[-1,0,1], m-n]] + [[hashimoto_factor(p,d-1), k] for p,k in factors]
    tr = [0]*5
    for p,k in fac:
        for i,x in enumerate(power_sums(p,4)):
            tr[i] += x*k
    # Independent oriented triangles and squares, with a marked origin.
    tri = square = 0
    for row in adj:
        common = Counter(v for u in row for v in adj[u])
        tri += sum(common[u] for u in row)
        square += sum(c*(c-1) for c in common.values())-d*(d-1)
    need(tr == [2*m,0,0,tri,square], "non-backtracking trace")
    return dict(factors=fac, traces_0_to_4=tr, zeta_inverse="reverse characteristic, grade 2m")


def certify(doc, adj, bip, factors, blocks=None, representatives=None):
    """Rebuild every field from a proposed integer factor list."""
    n, d = len(adj), len(adj[0])
    need(not doc["directed"] and d >= 3 and all(len(row)==d for row in adj), "regular spectrum")
    for p,k in factors:
        need(type(p) is list and 2 <= len(p) <= n+1 and p[-1] == 1 and
             all(type(c) is int for c in p) and type(k) is int and 0 < k <= n, "factor syntax")
    need(sum((len(p)-1)*k for p,k in factors)==n, "characteristic degree")
    need(len(set(tuple(p) for p,k in factors)) == len(factors), "duplicate factors")
    need([[-d,1],1] in factors and (([[d,1],1] in factors) == bip), "trivial eigenvalues")
    if blocks is None:
        reps = representatives or [(s,1) for s in range(n)]
        evidence = dict(method="closed walks", roots=len(reps), traces=check_moments(factors, adj, reps))
    else:
        need(product(factors) == product([(p,1) for p in blocks]), "Walsh factors")
        evidence = dict(method="Walsh characters", blocks=blocks)
    q = 4*(d-1)
    info = []
    outside, boundary = [0,0], [0,0]
    upper, reflected = [], []
    for p,k in factors:
        if p == [-d,1] or (bip and p == [d,1]):
            continue
        seq = sturm(p)
        data = tails(seq, q)
        vs = data["variations"]
        need(vs[0]-vs[-1] == len(p)-1, "nonreal spectrum")
        for i in range(2):
            outside[i] += k*data["strict"][i]
            boundary[i] += k*data["boundary"][i]
        upper.append(largest(seq,d))
        # (-1)^j S_j(-x) is the Sturm sequence of p(-x).
        mirror = [[v if (i+j)%2==0 else -v for i,v in enumerate(row)]
                  for j,row in enumerate(seq)]
        reflected.append(largest(mirror,d))
        encoded = seq if len(p)<=100 else [[hex(x) for x in row] for row in seq]
        info.append(dict(poly=p, mult=k, sturm_sha256=digest(encoded), **data))
    l2 = [max(row[i] for row in upper) for i in range(2)]
    rho = [max(row[i] for row in upper+reflected) for i in range(2)]
    return dict(id=doc["id"], label="N0", witness_sha256=digest(doc), degree=d,
                factors=factors, proof=evidence, sturm=info, threshold_squared=q,
                strict_outside=outside, at_boundary=boundary, ramanujan=outside==[0,0],
                lambda2=[ratio(x) for x in l2], nontrivial_radius=[ratio(x) for x in rho],
                gap=[ratio(d-x) for x in reversed(l2)], hashimoto=hashimoto(adj,factors,d))
