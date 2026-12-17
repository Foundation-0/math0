"""Exact finite checks for the two filters on binomial differences."""
from fractions import Fraction
from hashlib import sha256
import json
from math import comb
from pathlib import Path

CAP = 20
CHECKS = 0


def require(ok, detail):
    global CHECKS
    if not ok:
        raise ValueError(detail)
    CHECKS += 1


def choose(top, low):
    if top >= 0:
        return comb(top, low)
    return (-1)**low * comb(low-top-1, low)


def direct(x, s, m):
    return sum(comb(x, j)*(-4)**(x-j)*comb(2*j, j)*choose(m*x+s*j, s*j)
               for j in range(x+1))


def residue(x, s, m, p, cap):
    """Consecutive ratios. Keep one common unit denominator for the whole sum."""
    mod = p**cap
    b = m*x
    end = min(x, (-b-1)//s) if s and b < 0 else x
    powers = [p**i for i in range(cap)]
    unit = total = pow(-4 if p != 2 else -1, x, mod)
    order = 0 if p != 2 else 2*x
    if p == 2:
        total = total * pow(2, order, mod) % mod
    common = 1
    for j in range(end):
        num = (x-j)*(2*j+1)
        den = -2*(j+1)**2
        for i in range(s*j+1, s*j+s+1):
            num *= b+i
            den *= i
        while num % p == 0:
            order += 1
            num //= p
        while den % p == 0:
            order -= 1
            den //= p
        if order < 0:
            raise ArithmeticError((p, x, s, m, j))
        unit = unit*num % mod
        common = common*den % mod
        total = (total*den + (unit*powers[order] if order < cap else 0)) % mod
    return total*pow(common, -1, mod) % mod


def order_at(x, p, cap=CAP):
    if x % p**cap == 0:
        return None
    e = 0
    while x % p == 0:
        e += 1
        x //= p
    return e


def trace(p, s):
    if s not in (3, 4) or p < 5:
        return 0
    return p-sum((x**3 + (1 if s == 3 else -x) - y*y) % p == 0
                 for x in range(p) for y in range(p))


def filters(values, p, a, cap):
    mod = p**cap
    delta = [0] + [(v-u) % mod for u, v in zip(values, values[1:])]

    def apply(seq, j):
        return [0 if r < 2 else
                (v-a*p**j*seq[r-1]+p**(2*j+1)*seq[r-2]) % mod
                for r, v in enumerate(seq)]

    first = apply(delta, 1)
    return delta, first, apply(first, 2)


def rational_mod(z, mod):
    return z.numerator*pow(z.denominator, -1, mod) % mod


def weight(k):
    return Fraction(comb(2*k, k), 4**k)


def regular_constant(p, k):
    if k:
        first = (weight(p*k)/weight(k)-1)/k
    else:
        q = 4**(p-1)-1
        first = sum(Fraction((-q)**i, i) for i in range(1, 9))
    return first + p*sum(weight(p*k+d)/((p*k+d)*weight(k)) for d in range(1, p))


def finite_difference(p, omit_last=False):
    w = (p-1)//2
    z = sum((-1)**(w-k)*comb(w, k)*regular_constant(p, k) for k in range(w+1-int(omit_last)))
    return rational_mod(z, p**7)


def harmonics(p):
    w = (p-1)//2
    h = [0]
    for i in range(1, p):
        h.append((h[-1]+pow(i, -1, p)) % p)
    poly = [comb(d+w, w) % p for d in range(p)]
    deriv = [0]*p
    for d in range(p):
        # Forward interpolation of the derivative in the prime field.
        deriv[d] = sum(poly[(d-i) % p]*pow(i, -1, p) for i in range(1, p)) % p
        z = rational_mod(weight(d), p)
        require(poly[d] == z, ("weight", p, d))
        want = z*(h[w-d]-h[d]) if d <= w else rational_mod(2*weight(d)/p, p)
        require((deriv[d]-want) % p == 0, ("derivative", p, d))
        z = deriv[d]+sum(poly[j]*pow(j-d, -1, p) for j in range(p) if j != d)
        require(z % p == 0, ("exceptional digit", p, d))
    terms = [0]+[(deriv[d]*pow(d, -1, p)-poly[d]*pow(d, -2, p)) % p
                 for d in range(1, p)]
    require((2*sum(terms)+h[w]**2) % p == 0, ("linear k", p))
    z = sum(poly[d]*(-h[w]-h[d-1])*pow(d, -1, p) for d in range(1, w+1))
    require((2*z-h[w]**2) % p == 0, ("linear x", p))
    for s in range(3, p+2):
        if s == p:
            continue
        z = sum(s*poly[d]*h[s*d % p]*pow(d, -1, p)+(s*d//p)*terms[d]
                for d in range(1, p))
        require(z % p == 0, ("linear mx", p, s))


def carry(p, s, m, n, depth):
    """Compute the two normalized digits using only the carry states."""
    u = order_at(n, p)
    l = n//p**u
    w = (p-1)//2
    weights = [rational_mod(weight(d), p) for d in range(w+1)]
    v = [0]*(s//2+1)
    v[0] = (4**(p-1)-1)//p % p
    for d in range(1, w+1):
        i = s*d//p
        v[i] = (v[i]-weights[d]*pow(d, -1, p)) % p
    functional = [
        (-4)**l * sum((-1)**j*comb(l-1, j)*rational_mod(weight(j), p)
                      * choose(m*l+s*j+i, s*j+i) for j in range(l)) % p
        for i in range(len(v))]
    states, digits = [], []
    for _ in range(depth+u):
        states.append(v)
        digits.append(sum(a*b for a, b in zip(functional, v)) % p)
        nxt = [0]*len(v)
        for i, a in enumerate(v):
            for d, b in enumerate(weights):
                j = (i+s*d)//p
                nxt[j] = (nxt[j]+a*b) % p
        v = nxt
    return states[u:], digits[u:]


def check_tower(params, depth):
    p, s, m, n = params
    a = trace(p, s)
    values = []
    for r in range(depth+1):
        x = n*p**r
        z = residue(x, s, m, p, CAP)
        values.append(z)
        if x <= 80:
            require((z-direct(x, s, m)) % p**CAP == 0, ("direct", params, x))
    seqs = filters(values, p, a, CAP)
    delta, first, second = seqs
    if p > 2:
        _, digits = carry(p, s, m, n, depth)
    for r in range(1, depth+1):
        if p > 2:
            h = r+order_at(n, p)
            require((delta[r]-n*p**r*digits[r-1]) % p**(h+1) == 0,
                    ("raw digit", params, r))
            if r >= 2:
                z = digits[r-1]-a*digits[r-2]
                require((second[r]-n*p**r*z) % p**(h+1) == 0,
                        ("filtered digit", params, r))
        if r >= 4:
            coeffs = [1, -a*(p+p*p), p**3*(1+a*a+p*p), -a*p**5*(1+p), p**8]
            flat = sum(c*delta[r-i] for i, c in enumerate(coeffs))
            require((flat-second[r]) % p**CAP == 0, ("convolution", params, r))
        matched = p >= 5 and (s in (3, 4) or (s >= 3 and (p+1) % s == 0))
        if matched and r >= 2:
            bound = {2: 3, 3: 5, 4: 8}.get(r, 3*h-4)
            require(bound < CAP and second[r] % p**bound == 0, ("bound", params, r))
            floor = 2*r-1 if a else (5*r)//2-2
            require(first[r] % p**floor == 0, ("first filter", params, r))
    orders = [[order_at(x, p) for x in seq[1:]] for seq in seqs]
    return dict(parameters=params, trace=a, values=values, orders=orders)


def cases():
    grid = {}
    for p in (2, 3, 5, 7, 11, 13):
        for s in sorted({0, 1, 2, 3, 4, 5, 6, 8, p, p+1, 2*p+1, 53}):
            for m, n in ((1, 1), (-1, 2), (p, 1), (1, p), (0, 1)):
                depth = 5 if p <= 3 else 3 if p <= 7 else 2
                grid[p, s, m, n] = depth
        grid[p, 3, 1, 1] = 5
        grid[p, 4, 1, 1] = 5 if p <= 7 else 4
    for params in ((5, 5, 3, 2), (5, 8, 1, 1), (5, 12, 1, 1), (5, 3, 2, 1),
                   (5, 6, 1, 1), (7, 4, 2, 1), (7, 8, 1, 1), (5, 3, 1, 5),
                   (5, 5, 1, 1), (7, 6, 1, 1), (5, 4, -1, 2)):
        grid[params] = 5
    grid[5, 3, 1, 1] = 7
    grid[5, 6, 1, 1] = 7
    # Larger primes, with steps dividing p+1 other than 3 and 4, to depth four or five.
    for p, depth, steps in ((11, 5, (6, 12)), (13, 5, (7, 14)),
                            (17, 4, (6, 9, 18)), (23, 4, (8, 12, 24))):
        for s in steps:
            for m, n in ((1, 1), (-1, 2), (2, 1), (-1, 1)):
                grid[p, s, m, n] = depth
    return [check_tower(key, depth) for key, depth in sorted(grid.items())]


def centre():
    rows = []
    for p in (2, 3, 5, 7, 11, 13):
        w = sum(pow(i, -2, p**2) for i in range(1, p)) % (p**2)
        for n in sorted({1, (p+1)//2, p, p+1}):
            u = order_at(n, p)
            cn = comb(2*n, n)
            c = order_at(cn, p)
            vals = []
            prev = (-1)**n*cn
            for r in range(1, 6):
                h = u+r
                v = 3*h+c-int(p < 5)
                x = n*p**r
                # Bound the size of direct integer controls, independently of the ratio.
                if x > 40000:
                    break
                cur = (-1)**x*comb(2*x, x)
                require(order_at(cur-prev, p, v+2) == v, ("centre", p, n, r))
                if p >= 5:
                    digit = (-1)**n*(cn//p**c)*(n//p**u)**3*(-w//p)
                    require(((cur-prev)//p**v-digit) % p == 0, ("centre digit", p, n, r))
                vals.append(v)
                prev = cur
            rows.append([p, n, c, vals])
    p = 16843
    z = -sum(pow(i, -2, p**3) for i in range(1, p)) % p**3
    require(z == 3323*p**2 and (comb(2*p, p)//2-1) % p**5 == 3323*p**4,
            ("higher lift", z))
    return rows


def residues_test():
    # A complete short period and its signed translates at a fixed positive threshold.
    p, s, n, r, a, bound = 3, 5, 1, 2, 0, 3
    degree = s*n*p**r
    mod = p**(bound+1)

    def sample(m):
        vs = [direct(n*p**i, s, m) for i in range(r+1)]
        return filters(vs, p, a, bound+1)[2][r]

    diff = [sample(j) for j in range(degree+1)]
    coeff = []
    while diff:
        coeff.append(diff[0])
        diff = [(b-a) % mod for a, b in zip(diff, diff[1:])]
    period = 3*mod
    counts = [0, 0, 0]
    for i in range(period):
        z = sum(comb(i, j)*b for j, b in enumerate(coeff)) % mod
        require(z == sample(i) == sample(i-period) == sample(i+period), ("classes", i))
        counts[0 if z % 27 else 1 if z else 2] += 1
    require(min(counts) > 0, ("class counts", counts))
    return dict(parameters=[p, s, n, r, a, bound], period=period,
                coefficients=coeff, fail_equal_lift=counts)


def curve_polynomial(p):
    """Reduced L-polynomial of y^2=x^5+1 from point counts over F_p and F_{p^2}."""
    def points(elements, mul, add, one):
        squares = {}
        for y in elements:
            z = mul(y, y)
            squares[z] = squares.get(z, 0)+1
        affine = sum(squares.get(add(mul(mul(mul(x, x), mul(x, x)), x), one), 0)
                     for x in elements)
        return affine+1  # one point at infinity
    # F_{p^2} is F_p[i] with i^2=-1, which needs p=3 mod 4.
    require(p % 4 == 3, ("no square root of minus one", p))
    n1 = points(range(p), lambda a, b: a*b % p, lambda a, b: (a+b) % p, 1)
    n2 = points([(a, b) for a in range(p) for b in range(p)],
                lambda u, w: ((u[0]*w[0]-u[1]*w[1]) % p, (u[0]*w[1]+u[1]*w[0]) % p),
                lambda u, w: ((u[0]+w[0]) % p, (u[1]+w[1]) % p), (1, 0))
    s1, s2 = p+1-n1, p*p+1-n2
    require((s1*s1-s2) % 2 == 0, ("integral e2", p))
    e2 = (s1*s1-s2)//2
    return [1, -s1, e2, -p*s1, p*p], [n1, n2]


def theorem4_setup():
    """Differences at p=7, s=5, m=n=1 (g=2) to depth 8=4g, with the curve polynomial."""
    p, s, m, n, r, g = 7, 5, 1, 1, 8, 2
    require(p >= 5 and 3 <= s <= p+1 and p % s and (p+1) % s and g == (s-1)//2,
            "theorem 4 hypotheses")
    poly, counts = curve_polynomial(p)
    mod = p**CAP
    values = [residue(n*p**i, s, m, p, CAP) for i in range(r+1)]
    delta = [0]+[(b-a) % mod for a, b in zip(values, values[1:])]

    def filtered(poly):
        """Order at depth r of the full convolution P(p^2 L) P(p L) Delta."""
        total = 0
        for i, a in enumerate(poly):
            for j, b in enumerate(poly):
                if i+j <= r:
                    total += a*b*p**(2*i+j)*delta[r-i-j]
        return order_at(total % mod, p)

    bound = 3*r-4*g
    order = filtered(poly)
    require(order == bound, ("theorem 4 equality", order, bound))
    raw = order_at(delta[r], p)
    require(raw < bound, ("raw order", raw))
    row = dict(parameters=[p, s, m, n], depth=r, point_counts=counts,
               polynomial=poly, bound=bound, order=order, raw_order=raw)
    return row, filtered


def digit_products():
    """Check the deletion of multiples directly, including the terminal digit."""
    def jac(l, t):
        return Fraction(comb(p*(l+t), p*l), comb(l+t, l))

    def beta(x, j):
        return -(-4)**x*(-1)**j*comb(x-1, j)*weight(j)*comb(m*x+s*j, s*j)

    for p, s in ((5, 3), (5, 4), (5, 6), (7, 3), (7, 4), (7, 8)):
        for m in (0, 1, p):
            for x in (1, 3, p):
                for k in range(x):
                    ratio = (4**((p-1)*(x-k))*jac(k, x-k)*jac(m*x, s*k)*jac(k, k))
                    for d in range(p):
                        if d:
                            ratio *= Fraction((p*k+d-p*x)*(2*(p*k+d)-1), 2*(p*k+d)**2)
                            for i in range(s*(d-1)+1, s*d+1):
                                if i % p:
                                    ratio *= 1+Fraction(p*m*x, p*s*k+i)
                        h = s*d//p
                        prefix = Fraction(comb(m*x+s*k+h, s*k+h), comb(m*x+s*k, s*k))
                        require(beta(x, k)*ratio*prefix == beta(p*x, p*k+d),
                                ("digit product", p, s, m, x, k, d))


def check_moments():
    # Verify the summation identities independently with rational weights.
    for s in (3, 4, 6, 8):
        for m in (0, 1, 3):
            for x in (1, 5, 7, 12):
                aa, bb, prod = [], [], []
                for k in range(x+1):
                    z = comb(x, k)*(-4)**(x-k)*comb(2*k, k)*comb(m*x+s*k, s*k)
                    aa.append(z)
                    bb.append(Fraction((k-x)*z, x))
                    prefix = [Fraction(1)]
                    for i in range(1, s+1):
                        prefix.append(prefix[-1]*(s*k+i+m*x)/(s*k+i))
                    prod.append(prefix[-1])
                    if s == 4:
                        high = (1-m*x)*Fraction(m*x, 4*k+3)*prefix[1]
                        require(high == prefix[3]-prefix[2]-m*x*(prefix[2]-prefix[1]),
                                ("half shift", x, k, m))
                for j in range(6):
                    g = [Fraction(k**j) for k in range(x+2)]
                    z = sum(b*((k+Fraction(1, 2))*prod[k]*g[k+1]-k*g[k])
                            -x*(a+b)*g[k] for k, (a, b) in enumerate(zip(aa, bb)))
                    require(z == 0, ("moment", s, m, x, j))


def check_bucket():
    out = []
    for p, s, expected in ((3109, 3, 3805416), (7, 4, 42)):
        w = 1
        z = 0
        for d in range(1, (p+1)//2):
            w = w*(2*d-1)*pow(2*d, -1, p**2) % p**2
            if s*d >= p:
                z += 4*w*pow(d, -1, p**2)
        require(z % p**2 == expected, ("carry bucket", p))
        out.append([p, s, z % p**2])
    return out


def verify_known(rows):
    table = {tuple(row["parameters"]): row for row in rows}
    key = (5, 5, 3, 2)
    require([direct(x, 5, 3) for x in (2, 10)] == [40672, 557685434623077887089260672],
            "exact first difference")
    require(table[key]["orders"] == [[4, 7, 10, 12, 15], [None, 7, 7, 10, 13],
                                    [None, 7, 7, 10, 12]], "initial tower")
    for params, orders in (
            ((5, 3, 1, 1), [8, 11, 14, 17]), ((7, 4, 1, 1), [8, 11]),
            ((5, 3, 2, 1), [8, 12]), ((7, 4, 2, 1), [8, 11]),
            ((5, 6, 1, 1), [8, 11, 14, 17]), ((5, 8, 1, 1), [4, 5]),
            ((3, 4, 1, 1), [7, 10]), ((2, 3, 1, 1), [7, 9])):
        require(table[params]["orders"][2][3:] == orders, ("known row", params))


def reject_mutations(rows, differences, states, theorem4, filtered):
    # Each alteration is tested by a distinct invariant used on the clean data.
    labels = []

    def reject(name, passed):
        if passed:
            raise ValueError(("mutation accepted", name))
        labels.append(name)

    x = rows[(5, 3, 1, 1)]["values"]
    delta, first, second = filters(x, 5, 0, CAP)
    reject("wrong second twist", (first[5]+5**4*first[3]-second[5]) % 5**CAP == 0)
    reject("reversed first sign", (delta[3]-5**3*delta[1]-first[3]) % 5**CAP == 0)
    reject("zero trace at split prime",
           filters(rows[(5, 4, 1, 1)]["values"], 5, 0, CAP)[2][4] % 5**8 == 0)
    reject("missing resonant digit", finite_difference(5, omit_last=True) == differences[0])
    altered = states[1].copy()
    altered[1] = (altered[1]+1) % 5
    reject("changed carry coordinate", [(3*v) % 5 for v in altered] == states[2])
    reject("one extra digit at depth four", second[4] % 5**9 == 0)
    p2 = theorem4["polynomial"][4]
    reject("wrong sign in Theorem 4 polynomial",
           filtered([1, 0, 0, 0, -p2]) >= theorem4["bound"])
    reject("trivial polynomial in Theorem 4", filtered([1]) >= theorem4["bound"])
    return labels


def main():
    rows = cases()
    verify_known(rows)
    check_moments()
    digit_products()
    for p in (5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43):
        harmonics(p)
    differences = [finite_difference(p) for p in (5, 7)]
    require(differences == [5**6, 2*7**6], ("resonance", differences))
    cycles = {}
    for p, s in ((5, 8), (5, 12), (3, 8)):
        states, digits = carry(p, s, 1, 1, 6)
        require(states[1] == states[5], ("period", p, s))
        cycles[f"{p},{s}"] = [states, digits]
    states, digits = cycles["5,8"]
    require([3*v % 5 for v in states[1]] == states[2] and digits[:2] == [3, 1],
            "eigenvector")
    require(cycles["3,8"][1][:5] == [1, 1, 1, 2, 2], "ternary cycle")
    require(cycles["5,12"][1][1:5] == [0, 2, 3, 1], "trace obstruction")
    table = {row["parameters"]: row for row in rows}
    theorem4, filtered = theorem4_setup()
    cert = dict(verdict="N1 local deductions with finite arithmetic checks",
                parameters=["p", "s", "m", "n"], cap=CAP,
                convention="Values start at zero, orders at one. Null means zero modulo p^cap.",
                order_columns=["Delta", "F", "G"], towers=rows, centre=centre(),
                carry_cycles=cycles, bucket_mod_p2=check_bucket(), resonances=differences,
                newton=residues_test(), rejected=reject_mutations(table, differences, states, theorem4, filtered),
                theorem4=theorem4)
    require(cert["newton"]["fail_equal_lift"] == [81, 108, 54], "period counts")
    cert["checks"] = CHECKS
    # Keep each tower on one line for independent inspection and diffs.
    cert.pop("towers")
    header = json.dumps(cert, sort_keys=True, indent=1)[:-2]
    lines = [json.dumps(row, sort_keys=True) for row in rows]
    data = (header+',\n "towers": [\n  '+',\n  '.join(lines)+'\n ]\n}\n').encode()
    if len(json.loads(data)["towers"]) != len(rows):
        raise ValueError("incomplete certificate")
    path = Path(__file__).with_name("Q21_FORCING_CERT.json")
    path.write_bytes(data)
    print(f"PASS checks={CHECKS} families={len(rows)} mutations={len(cert['rejected'])}")
    print(f"SHA256={sha256(data).hexdigest()}")


if __name__ == "__main__":
    main()
