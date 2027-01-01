"""Exact finite certificates for the retracing and pressure feedback theorems."""

from fractions import Fraction as F
from itertools import product


def check(ok, *where):
    if not ok:
        raise ArithmeticError(where)


def dot(u, v):
    return sum((a * b for a, b in zip(u, v, strict=True)), F(0))


def transpose(m):
    return tuple(zip(*m, strict=True))


def act(m, x):
    return tuple(dot(row, x) for row in m)


def mul(m, n):
    return tuple(act(transpose(n), row) for row in m)


def sub(m, n):
    return tuple(tuple(x - y for x, y in zip(u, v, strict=True))
                 for u, v in zip(m, n, strict=True))


def det(m):
    (a, b), (c, d) = m
    return a * d - b * c


def inv(m):
    (a, b), (c, d) = m
    f = F(1, det(m))
    return ((d * f, -b * f), (-c * f, a * f))


def diag(a, d):
    return ((a, 0), (0, d))


I = diag(1, 1)


def gram(m):
    return mul(transpose(m), m)


def expands(m):
    """Compare the larger Gram root to one without evaluating its radical."""
    h = gram(m)
    trace = h[0][0] + h[1][1]
    disc = trace ** 2 - 4 * det(h)
    check(disc >= 0, "Gram roots", m)
    return trace > 2 or disc > (2 - trace) ** 2


def loop(u, d):
    v = inv(u)
    r = mul(v, mul(d, u))
    defect = sub(mul(d, u), mul(u, d))
    check(sub(r, d) == mul(v, defect), "commutator", u, d)
    h = gram(v)
    slack = sub(h, mul(d, mul(h, d)))
    check(sub(I, gram(r)) == mul(transpose(u), mul(slack, u)), "metric", u, d)
    check(det(r) == det(d) and r[0][0] + r[1][1] == d[0][0] + d[1][1],
          "similarity", u, d)
    return r


def shear(s):
    return ((1, s), (0, 1))


def audit_retracing():
    a_count = [0, 0]
    pairs = 0
    dampings = tuple(F(i, 8) for i in range(1, 9))
    for r, t in product(dampings, repeat=2):
        d = diag(r, t)
        orth = ((F(3, 5), -F(4, 5)), (F(4, 5), F(3, 5)))
        check(not expands(loop(orth, d)), "orthogonal", d)
        other = ((0, 1), (-1, 1))
        rd = mul(loop(other, d), d)
        check(rd == ((r*t, t*(r-t)), (0, r*t)) and not expands(rd), "RD null")
        u = ((5, 2), (2, 1))
        rd = mul(loop(u, d), d)
        check(rd[0][0]+rd[1][1] == r*r+t*t+4*(r-t)**2, "determinant-one trace")
        check((det(sub(I, rd)) < 0) == (4*(r-t)**2 > (1-r*r)*(1-t*t)),
              "positive trace spectral threshold")
        for s in (F(i, 2) for i in range(-10, 11)):
            m = loop(shear(s), d)
            check(m == ((r, s * (r - t)), (0, t)), "shear")
            dual = mul(transpose(shear(s)), mul(d, transpose(shear(-s))))
            check(mul(dual, m) == gram(m), "alternating retraces")
            if d == I:
                check(m == I and mul(m, d) == I, "inviscid")
            for j, out in enumerate((m, mul(m, d))):
                a, b, c = r ** (j + 1), s * (r - t) * t ** j, t ** (j + 1)
                gap = (1 - a*a) * (1 - c*c) - b*b
                check(det(sub(I, gram(out))) == gap, "slack", out)
                check(expands(out) == (gap < 0), "threshold", out)
                if s == 0 or r == t:
                    check(gap >= 0, "commuting null")
                a_count[j] += int(gap < 0)
            pairs += 1
    # Exact tangency and scale dependence.
    m = loop(shear(F(24, 7)), diag(F(3, 5), F(5, 13)))
    check(det(sub(I, gram(m))) == 0 and not expands(m), "unit tangency")
    d = diag(F(3, 5), F(1, 5))
    check(expands(loop(shear(3), d)) and
          not expands(loop(shear(3), mul(d, diag(F(1, 2), F(1, 2))))), "scale")
    d = diag(F(3, 4), F(1, 4))
    n = loop(((2, 1), (1, 1)), d)
    check(act(n, (1, 0)) == (F(5, 4), -1) and expands(n), "normal transport")
    double = mul(loop(((5, 2), (2, 1)), d), d)
    check(det(sub(I, double)) == -F(151, 256), "spectral gain after second pass")
    print(f"A  shear triples={pairs}  gain R={a_count[0]}  gain RD={a_count[1]}")
    print("A  unit tangency s=24/7  normal U expands  det(I-RD)=-151/256")


def conv(p, q):
    v = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            v[i + j] += a * b
    return v


def derivative_poly(k, p):
    ab = conv([4+k, 4, 1], [4, 8, 8+k, 4, 1])
    n = [4+k, 6, 4, 1]
    diff = [x-y for x, y in zip(conv(n, n), ab, strict=True)]
    check(diff == [k*(4+k), 4*k, -k*(4+k), -6*k, -2*k, 0, 0], "RD polynomial")
    return [a - (p*p-1)*b for a, b in zip(diff, ab, strict=True)]


def evaluate(coefficients, z):
    result = 0
    for a in reversed(coefficients):
        result = result*z + a
    return result


def audit_reversed_derivative(k):
    # Coefficients in increasing powers of z, with r the faster mode.
    a = [4+k, 4+2*k, 1+k]
    b = [4, 8, 8+k, 4+2*k, 1+k]
    n = [4+k, 6+3*k, 4+3*k, 1+k]
    ab = conv(a, b)

    def diff(poly):
        return [i*x for i, x in enumerate(poly) if i]

    lhs = conv(diff(n), ab)
    rhs = conv(n, diff(ab))
    observed = [2*x-y for x, y in zip(lhs, rhs, strict=True)]
    coefficients = [4*(4+k), 52+12*k-k*k, 48-6*k*k, -8-40*k-15*k*k,
                    -40-62*k-20*k*k, -27-42*k-15*k*k, -8-14*k-6*k*k,
                    -(1+k)**2, 0]
    check(observed == [2*k*x for x in coefficients], "reversed derivative", k)
    signs = [x > 0 for x in coefficients if x]
    check(signs == sorted(signs, reverse=True) and signs[0] and not signs[-1],
          "one sign change", k)


def audit_optima():
    # R with rate pair (1,3). u=exp(-nu) and w=sinh(nu)^2.
    k, p = 9, 2
    w = F(1, 5)
    check((1+k)*(1+w) == p*p*(1+(1+k)*w), "R stationary")
    for i in range(1, 41):
        u = F(i, 40)
        d = diag(u, u**3)
        out = loop(shear(3), d)
        check(det(sub(I, gram(out))) == (1-u*u)**2 * (1-8*u*u+u**4), "R window")
        if i < 40:
            v = (1-u*u)**2 / (4*u*u)
            check(expands(out) == (v < F(3, 2)), "R crossing")
    for alpha, beta in product(range(1, 6), range(2, 9)):
        if alpha >= beta:
            continue
        p = F(beta+alpha, beta-alpha)
        for k in (0, 1, 9, 16, 64, 4*(p*p-1)):
            poly = derivative_poly(k, p)
            check(all(c < 0 for c in poly[2:]), "RD high terms")
            check((poly[0] > 0) == (k > 4*(p*p-1)), "RD onset")
            check(poly[0] > 0 or poly[1] < 0, "RD decreasing")
    poly = derivative_poly(16, 2)
    check(evaluate(poly, F(1, 16)) > 0 > evaluate(poly, F(1, 8)), "RD isolation")
    u = F(19, 20)
    d = diag(u, u**3)
    check(expands(mul(loop(shear(4), d), d)), "RD witness")
    for k in (F(1, 8), F(16, 9), 1, 2, 3, 4, 8, 16, 64, 100):
        audit_reversed_derivative(k)
    for v, expected in ((F(99, 100), 1), (F(9, 10), -1), (F(4, 5), 1)):
        for d, sign in ((diag(v**9, v), expected), (diag(v, v**9), 1)):
            rd = mul(loop(shear(F(4, 3)), d), d)
            check(sign*det(sub(I, gram(rd))) > 0, "delayed gain", v, d)
            check(expands(rd) == (sign < 0), "reversed Gram root")
    print("A  rates 9,1  s=4/3 RD delayed gain at 9/10 between nulls 99/100,4/5")
    print("A  rates 1,3  s=3 R peak sinh(nu)^2=1/5  endpoint=3/2")
    print("A  rates 1,3  s=4 RD peak 1/16 < exp(2nu)-1 < 1/8")


def audit_registers():
    # Literal forward shear, modular damping, reverse shear and baseline undo.
    trials = 0
    for w in range(1, 6):
        m = 2**w
        r, t = 3*pow(5, -1, m) % m, pow(5, -1, m)
        for s in range(9):
            lost = 0
            for a, b in product(range(m), repeat=2):
                u, v = (a+s*b) % m, b
                u, v = r*u % m, t*v % m
                u = (u-s*v) % m
                restored = (pow(r, -1, m)*u % m, pow(t, -1, m)*v % m)
                check(restored == ((a+2*s*pow(3, -1, m)*b) % m, b), "word trace")
                lost += int(restored != (a, b))
                trials += 1
            check((lost == 0) == (2*s % m == 0), "word criterion", m, s)
    for s, gain in ((1, False), (3, True), (4, True)):
        check(expands(loop(shear(s), diag(F(3, 5), F(1, 5)))) == gain, "real lift")
    check((2 ^ 1) == 3 and ((3 & 2) ^ 1) == 3, "low bit loss")
    print(f"A  register traces={trials}  w=3 restoration for s=1,3,4: no,no,yes")


def harmonic(boundary):
    """Return the two interior triples in order from source to ground."""
    return tuple((3*h, 2*h, h) for h in act(((F(2, 12), F(1, 12)),
                                             (F(1, 12), F(2, 12))), boundary))


def audit_harmonic():
    for u, v in product(range(-4, 5), repeat=2):
        boundary = (8*u - 4*v, 8*v - 4*u)
        balls = harmonic(boundary)
        for row, (c, f, h), drop in zip(((2, 1), (1, 2)), balls, (u, v), strict=True):
            check(3*(c-f) + 3*c - dot(row, boundary) == 0, "C equation")
            check(2*f == c+h and 2*h == f and c-f == drop, "F,G equations")
        drops = tuple(c-f for c, f, h in harmonic((4*(u+v), 4*(u-v))))
        check(drops == (u+F(v, 3), u-F(v, 3)), "mean readout")
    collapsed = ((F(1, 8), F(1, 8)),)*2
    check(det(collapsed) == 0 and act(collapsed, (1, -1)) == (0, 0), "contact rank")
    print("B  disjoint balls  81 two-drop targets  equal contacts lose rank")


def stable_by_roots(m):
    t = m[0][0] + m[1][1]
    delta = det(m)
    disc = t*t - 4*delta
    if disc < 0:
        return delta < 1
    return abs(t) < 2 and disc < (2-abs(t))**2


def feedback(a, q, g):
    return ((a, 1), (-g, q))


def audit_threshold():
    total = stable = suppressed = 0
    for i, j, h in product(range(1, 9), range(8), range(-64, 81)):
        a, q, g = 1+F(i, 8), F(j, 8), F(h, 64)
        m = feedback(a, q, g)
        lower, upper = (a-1)*(1-q), 1-a*q
        ok = stable_by_roots(m)
        total += 1
        check(ok == (lower < g < upper), "stability", a, q, g)
        if ok:
            stable += 1
            dc = act(inv(sub(I, m)), (0, 1))[1]
            check(dc == -(a-1)/(g-lower), "DC")
            check((abs(dc) < 1/(1-q)) == (2*lower < g), "suppression")
            check(abs(dc) > (a-1)/(2-a-q), "infimum")
            check((a*q-1+g)**2 < (a*q-1)**2, "quarter frequency obstruction")
            suppressed += int(2*lower < g)
    a, q = F(5, 4), F(1, 4)
    for g, ok in ((F(3, 16), False), (F(3, 8), True), (F(11, 16), False)):
        m = feedback(a, q, g)
        check(stable_by_roots(m) == ok, "boundary")
        if ok:
            check(act(inv(sub(I, m)), (0, 1))[1] == -F(4, 3), "DC tie")
    m = feedback(a, q, F(1, 2))
    check(act(inv(sub(I, m)), (0, 1))[1] == -F(4, 5), "DC witness")
    for g, y3 in ((F(1, 2), F(13, 16)), (0, F(21, 16)), (-F(1, 2), F(29, 16))):
        state = (0, 0)
        for _ in range(3):
            x, y = act(feedback(a, q, g), state)
            state = (x, y+1)
        check(state[1] == y3, "finite step", g)
    print(f"B  gain triples={total}  stable={stable}  stable DC improvement={suppressed}")
    print("B  DC=-4/5 vs 4/3  step y3 feedback/open/reverse=13/16,21/16,29/16")


def energy(p, v):
    return dot(v, act(p, v))


def audit_interval_and_realization():
    a, q, g = F(5, 4), F(1, 4), F(1, 2)
    m = feedback(a, q, g)
    p = ((g, g), (g, 1))
    ell = (g, a-1)
    b = (-F(1, 2), 1)
    gap = g - (a-1)*(1-q)
    check(det(p) > 0 and p[0][0] > 0, "metric positivity")
    check(mul(transpose(m), mul(p, m)) == mul(diag(det(m), det(m)), p), "metric")
    check(det(m) == F(13, 16) < F(10, 11)**2, "metric rate")
    check(energy(p, b) == energy(inv(p), ell) == F(5, 8), "primal and dual")
    check(dot(ell, b) == 0 and 2*11*energy(p, b)/gap == 44, "interval bound")
    # Remove the open filter from the first three impulse samples.
    for c in (F(0), b[0], -a/(1+a*a), F(1, 3)):
        v = (c, 1)
        w = act(m, v)
        coeff = (v[1], w[1]-q*v[1], act(m, w)[1]-q*w[1])
        check(coeff == (1, -g*c, -g*(1+a*c)), "relative transfer")
        check(dot(coeff, coeff) == 1+g*g*(1+((1+a*a)*c+a)**2)/(1+a*a),
              "frequency cost")
    # A second realization in different coordinates, driven by identical inputs.
    s = ((2, 1), (1, 1))
    transformed = mul(s, mul(m, inv(s)))
    drive = act(s, b)
    readout = inv(s)[1]
    windows = 0
    for inputs in product((-1, 0, 1), repeat=6):
        x, y, z = 0, 0, F(1)
        alt = (0, 0)
        prefixes = [(0, 0)]
        for d in inputs:
            incident = (4*(x+z), 4*(x-z))
            mean = sum(c-f for c, f, h in harmonic(incident)) / 2
            check(mean == x, "hidden mode")
            step = act(transformed, alt)
            alt = tuple(u+v*d for u, v in zip(step, drive, strict=True))
            partial = prefixes[-1][0] + y
            x, y, z = a*x+y+b[0]*d, q*y+d-g*mean, z/a
            check(alt == act(s, (x, y)) and dot(readout, alt) == y, "realization")
            endpoint = dot(ell, (x, y))
            for old, start in prefixes:
                check(endpoint-start == gap*(partial-old), "interval identity")
                check(abs(partial-old) <= 44, "interval estimate")
                windows += 1
            prefixes.append((partial, endpoint))
    print(f"B  compensated windows={windows}  endpoint identity and recurrent readout verified")


def audit_joint_design():
    """Use the returned first coordinate as the actual feedback coefficient."""
    a, q = F(5, 4), F(1, 4)
    lower, upper = (a-1)*(1-q), 1-a*q
    count = simultaneous = 0
    for s, scale, i in product((1, 3, 4), (F(1, 8), F(4, 9), F(5, 4)), range(1, 41)):
        u = F(i, 40)
        r = loop(shear(s), diag(u, u**3))
        g = scale * act(r, (0, 1))[0]
        check(g == scale*s*u*(1-u*u), "joint coefficient")
        m = feedback(a, q, g)
        works = (expands(r) and stable_by_roots(m) and
                 abs(act(inv(sub(I, m)), (0, 1))[1]) < 1/(1-q))
        window = u < 1 and s*s*u*u > 1+u*u+u**4 and 2*lower < g < upper
        check(works == window, "joint threshold", s, scale, u)
        if (s, scale, i) == (3, F(4, 9), 20):
            check(works and g == F(1, 2), "joint witness")
        count += 1
        simultaneous += int(works)
    print(f"C  joint triples={count}  simultaneous passes={simultaneous}  witness g=1/2")


def audit_switching_and_lift():
    d = diag(F(3, 5), F(1, 5))
    traces = set()
    switches = 0
    for s in (1, 3):
        r = loop(shear(s), d)
        traces.add((r[0][0]+r[1][1], det(r)))
        check(det(sub(I, gram(r))) == F(384-100*s*s, 625), "trace blind spot")
        check(mul(transpose(r), transpose(inv(r))) == I, "cotangent pairing")
        check(mul(shear(s), mul(r, shear(-s))) == d, "integral frames")
        for i in range(-16, 17):
            v = F(i, 8)
            x, y = (1-v*v)/(1+v*v), 2*v/(1+v*v)
            q = ((x, -y), (y, x))
            m = mul(q, r)
            tr = x*F(4, 5) + y*s*F(2, 5)
            check(gram(q) == I and det(m) == F(3, 25), "rotation")
            check(m[0][0]+m[1][1] == tr, "rotation trace")
            gap = min(det(sub(I, m)), det(sub(diag(-1, -1), m)))
            check((gap < 0) == (abs(tr) > 1+det(m)), "spectral threshold")
            if s == 3 and i == 8:
                check(gap == -F(2, 25), "quarter turn")
            switches += 1
    check(len(traces) == 1, "same determinant polynomial")
    print(f"C  rotations={switches}  quarter turn gap=-2/25  cotangent pairing verified")


def modular_product(a, b, m):
    x, y, z, t = a
    u, v, w, r = b
    return ((x*u+y*w) % m, (x*v+y*r) % m, (z*u+t*w) % m, (z*v+t*r) % m)


def flat_gate(a, kind, m):
    square = modular_product(a, a, m)
    if kind == 0:
        cube = modular_product(square, a, m)
        return tuple((3*x-2*y) % m for x, y in zip(square, cube, strict=True))
    fourth = modular_product(square, square, m)
    eighth = modular_product(fourth, fourth, m)
    top = modular_product(eighth, eighth, m)
    return tuple((4*x-y)*pow(3, -1, m) % m for x, y in zip(fourth, top, strict=True))


def idempotent(a, m):
    return modular_product(a, a, m) == tuple(x % m for x in a)


def audit_flat_gates():
    count = 0
    for a in product(range(8), repeat=4):
        if not idempotent(a, 2):
            continue
        for first in (0, 1):
            b = flat_gate(a, first, 8)
            check(idempotent(b, 4), "first lift")
            for second in (0, 1):
                check(idempotent(flat_gate(b, second, 8), 8), "second lift")
                count += 1
    for s in range(8):
        tilted = (1, s, 0, 0)
        for kind in (0, 1):
            check(flat_gate(tilted, kind, 8) == tilted, "persistent tilt")
    print(f"C  mixed idempotence lifts mod 8={count}  tilted projections fixed")


def main():
    audit_retracing()
    audit_optima()
    audit_registers()
    audit_harmonic()
    audit_threshold()
    audit_interval_and_realization()
    audit_joint_design()
    audit_switching_and_lift()
    audit_flat_gates()
    print("PASS  exact finite tests  NO_FORCED_LINK beyond matched maps")


if __name__ == "__main__":
    main()
