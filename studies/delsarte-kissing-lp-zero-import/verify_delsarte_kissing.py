"""Exact spherical LP search. Coefficients are in ascending monomial order.

For the relaxation, mass[t] is the average number of other points per row
at t. Each moment 1 + sum_t mass[t] P_k(t) must be nonnegative. Thus a
feasible mass distribution of total R-1 proves f(1) >= R f_0 for every LP
polynomial. It need not come from a geometric configuration. Conversely a
grid polynomial only gives a bound after certification on whole intervals.
"""
from fractions import Fraction as F
from math import comb, isqrt, ceil
from itertools import combinations, product
from collections import Counter

H = F(1, 2)


def check(ok, msg):
    if not ok:
        raise SystemExit(msg)


def add(a, b):
    return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)
            for i in range(max(len(a), len(b)))]


def scale(a, c):
    return [c*x for x in a]


def mul(a, b):
    p = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            p[i+j] += x*y
    return p


def ev(p, t):
    v = 0
    for a in reversed(p):
        v = v*t+a
    return v


def gegen(d, n):
    ps = [[F(1)], [0, F(1)]]
    for k in range(1, n):
        ps.append(scale(add([0]+scale(ps[k], 2*k+d-2), scale(ps[k-1], -k)),
                        F(1, k+d-2)))
    check(all(ev(p, 1) == 1 for p in ps), 'normalization')
    return ps


def expand(p, ps):
    r = p[:]
    c = [0]*len(p)
    for k in reversed(range(len(p))):
        c[k] = F(r[k], ps[k][k])
        r = add(r, scale(ps[k], -c[k]))
    check(not any(r) and sum(c) == ev(p, 1), 'expansion identity')
    return c


def base(roots, endpoint):
    p = [-H, 1]
    if endpoint:
        p = mul(p, [1, 1])
    for x in roots:
        p = mul(p, [x*x, -2*x, 1])
    return p


def simplex(cols, rhs):
    """Maximize sum of nonnegative masses with columns cols, Ax <= rhs."""
    m, n = len(rhs), len(cols)
    tab = [[F(x) for x in row] + [F(i == j) for j in range(m)] + [F(rhs[i])]
           for i, row in enumerate(zip(*cols))]
    tab.append([F(-1)]*n+[F(0)]*(m+1))
    basis = list(range(n, n+m))
    for _ in range(500):
        col = min(range(n+m), key=tab[-1].__getitem__)
        if tab[-1][col] >= 0:
            return tab[-1][n:-1], {j: tab[i][-1] for i, j in enumerate(basis)
                                   if j < n and tab[i][-1]}
        _, _, i = min((r[-1]/r[col], basis[i], i)
                      for i, r in enumerate(tab[:-1]) if r[col] > 0)
        basis[i] = col
        pivot = scale(tab[i], 1/tab[i][col])
        tab = [add(r, scale(pivot, -r[col])) if r[col] else r for r in tab]
        tab[i] = pivot
    raise SystemExit('pivot limit')


def grid(d, n, left=-1, cap=None, even=False, steps=6, allowance=None):
    """Exchange grid. A free cap price adds a count row. A prescribed
    allowance rescales each exceptional column to keep the RHS equal to 1.
    Grid optima only guide the search. All interval tests are separate.
    """
    ps = gegen(d, n)
    ks = list(range(2 if even else 1, n+1, 2 if even else 1))
    ts = {F(i, 32) for i in range(-32, 17) if i >= 32*left} | {F(left)}
    if cap:
        ts.add(-cap[0])
    if allowance:
        ts.add(-allowance[0])
    for s in range(steps):
        xs = sorted(ts)
        cols = [[-ev(ps[k], t) for k in ks]+([int(t < -cap[0])] if cap else [])
                for t in xs]
        if allowance:
            threshold, price = allowance
            cols = [scale(c, F(1)/(1-price)) if t < -threshold else c
                    for t, c in zip(xs, cols)]
        rhs = [1]*len(ks)+([cap[1]] if cap else [])
        w, masses = simplex(cols, rhs)
        support = {xs[j]: b for j, b in sorted(masses.items())}
        val = sum(masses.values())
        check(sum(a*b for a, b in zip(rhs, w)) == val and min(w) >= 0 and min(masses.values()) > 0
              and all(sum(cols[j][i]*b for j, b in masses.items()) <= u
                      for i, u in enumerate(rhs))
              and all(sum(a*b for a, b in zip(c, w)) >= 1 for c in cols), 'LP')
        ts = {t+h*F(1, 64 << s) for t in support for h in (-1, 0, 1)
              if left <= t+h*F(1, 64 << s) <= H} | {F(left), H}
        if cap:
            ts.add(-cap[0])
        if allowance:
            ts.add(-allowance[0])
    return 1+val, dict(zip(ks, w)), support, w[-1] if cap else 0


def eliminate(rows):
    """Solve the square system with the last column on the right."""
    for i in range(len(rows)):
        j = next(j for j in range(i, len(rows)) if rows[j][i])
        rows[i], rows[j] = rows[j], rows[i]
        rows[i] = scale(rows[i], F(1, rows[i][i]))
        for j, r in enumerate(rows):
            if j != i:
                rows[j] = add(r, scale(rows[i], -r[i]))
    return [r[-1] for r in rows]


def fit(d, roots, endpoint, zeros):
    b = base(roots, endpoint)
    ps = gegen(d, len(b)-1+len(zeros))
    candidates = [expand([0]*i+b, ps) for i in range(len(zeros)+1)]
    rows = [[v[k] if k < len(v) else F(0) for v in candidates] for k in zeros]
    r = eliminate([row[:-1]+[-row[-1]] for row in rows])+[F(1)]
    p = mul(b, r)
    return r, expand(p, ps)


def shift(p, t):
    return [sum(a*comb(i, j)*t**(i-j) for i, a in enumerate(p) if i >= j)
            for j in range(len(p))]


DATA = {
    3: ([-895, -478, -191], True, [6, 7]),
    4: ([-828, -409, -132], False, [7, 8]),
    5: ([-773, -440, -88], False, [6, 7, 8]),
    6: ([-707, -413, -57], False, [6, 7, 8]),
    7: ([-628, -436, -22], True, [7, 8]),
    8: ([-500, 0], True, []),
    9: ([-921, -560, -352, 45], False, [8, 9]),
    10: ([-762, -442, -254, 78], False, [9, 10]),
    24: ([-500, -250, 0, 250], True, []),
}


def witness(d):
    xs, endpoint, zeros = DATA[d]
    roots = [F(x, 1000) for x in xs]
    if d in (4, 10):
        lo, hi = roots[-1], roots[-1]+F(1, 1000)
        for _ in range(16):
            roots[-1] = (lo+hi)/2
            if fit(d, roots, endpoint, zeros)[1][zeros[0]-1] >= 0:
                lo = roots[-1]
            else:
                hi = roots[-1]
        roots[-1] = lo
    r, c = fit(d, roots, endpoint, zeros)
    # u = 1/2-t, v = 1+t. Write r = a+b*u+c*u^2+e*v*(u+u^2).
    a, b, q, h = ([x*(-1)**i for i, x in enumerate(shift(r, H))]+[0]*3)[:4]
    e = -h
    sos = [a, b-3*H*e, q-H*e, e]
    u, v = [H, -1], [1, 1]
    rebuilt = add(add([a], scale(u, sos[1])),
                  add(scale(mul(u, u), sos[2]), scale(mul(v, add(u, mul(u, u))), e)))
    check(min(sos) >= 0 and not any(add(rebuilt, scale(r, -1))), 'factor sign')
    check(all(isinstance(v, (int, F)) for v in c+sos+roots), 'exact data')
    check(c[0] > 0 and min(c) >= 0, 'positive type')
    check(d not in (8, 24) or sum(c)/c[0] == {8: 240, 24: 196560}[d], 'sharp')
    return roots, endpoint, sos, c, mul(base(roots, endpoint), r)


def e8(p):
    # Twice the usual coordinates, squared norm 8.
    vectors = [tuple(2*a if i == j else 2*b if i == k else 0 for i in range(8))
               for j, k in combinations(range(8), 2) for a, b in product((-1, 1), repeat=2)]
    vectors += [v for v in product((-1, 1), repeat=8) if v.count(-1) % 2 == 0]
    check(len(set(vectors)) == len(vectors) == 240, 'E8 size')
    expected = {-1: 1, -H: 56, 0: 126, H: 56, 1: 1}
    for x in vectors:
        hist = Counter(F(sum(a*b for a, b in zip(x, y)), 8) for y in vectors)
        check(hist == expected, 'E8 row')
    check(all(ev(p, t) == 0 for t in hist if t != 1), 'E8 contacts')
    for q in gegen(8, 6)[1:]:
        check(sum(n*ev(q, t) for t, n in hist.items()) == 0, 'E8 moment')
    print('E8 240 rows, counts (-1,-1/2,0,1/2,1) = 1,56,126,56,1; slackness k=1..6')


def all_degrees(d, mass):
    """Prove all moment inequalities for the rational relaxation witness.

    For p=P_k(t), q=P_(k-1)(t), energy p²+(q-tp)²/(1-t²) dominates p².
    The next energy equals p²+(k/(k+d-2))²*(q-tp)²/(1-t²), hence decreases.
    At -1 use parity. Rounded-up rational square roots bound the entire tail.
    """
    check(all(-1 <= t <= H and x > 0 for t, x in mass.items()), 'dual domain')
    # For antipodal distributions odd moments vanish by parity. The
    # diagonal and its opposite contribute 2 to each even moment.
    paired = mass.get(-1) == 1 and all(mass.get(-t) == x for t, x in mass.items() if t != -1)
    old = dict.fromkeys(mass, F(1))
    now = {t: t for t in mass}
    for k in range(1, 201):
        moment = 1+sum(x*now[t] for t, x in mass.items())
        check(moment >= 0 and (k != 1 or moment == 0), f'moment {d},{k}')
        if k % 10 == 0:
            bound = 0
            for t, x in mass.items():
                if t == -1:
                    bound += 0 if paired else x
                else:
                    energy = now[t]**2+(old[t]-t*now[t])**2/(1-t*t)
                    u = F(1+isqrt(int(energy*10**12)), 10**6)
                    check(u*u >= energy, 'tail majorant')
                    bound += x*u
            if bound <= (2 if paired else 1):
                return k
        old, now = now, {t: ((2*k+d-2)*t*now[t]-k*old[t])/(k+d-2) for t in mass}
    raise SystemExit('tail inconclusive')


def bernstein(p, l, r):
    """Exact coefficients on a closed interval. Their maximum bounds p."""
    n = len(p)-1
    a = [v*(r-l)**i for i, v in enumerate(shift(p, l))]
    return [sum(a[i]*F(comb(j, i), comb(n, i)) for i in range(j+1))
            for j in range(n+1)]


def majorant(b, depth=17):
    """Subdivide where the convex hull still overestimates the endpoints."""
    upper = max(b)
    if depth == 0 or upper <= max(b[0], b[-1])+F(1, 10**8):
        return upper
    left, right = [b[0]], [b[-1]]
    while len(b) > 1:
        b = [(x+y)*H for x, y in zip(b, b[1:])]
        left.append(b[0])
        right.append(b[-1])
    return max(majorant(left, depth-1), majorant(right[::-1], depth-1))


def up(x, scale_by=10**8):
    return F(ceil(x*scale_by), scale_by)


def continuous(d, w, left):
    """Reduce f_0 by the proven maximum violation, retaining positive type."""
    ps = gegen(d, max(w))
    p = [F(1)]
    for k, x in w.items():
        p = add(p, scale(ps[k], F((x*10**10)//1, 10**10)))
    loss = max(0, up(majorant(bernstein(p, left, H))))
    p[0] -= loss
    c = expand(p, ps)
    check(c[0] == 1-loss and c[0] > 0 and min(c) >= 0, 'continuous LP')
    return p, c[0]


def cap_limit(t):
    # m points in the open cap give m² t² < ||sum y||² <= m(m+1)/2.
    check(2*t*t > 1, 'cap threshold')
    m = ceil(F(1)/(2*t*t-1))-1
    check((m+1)*(2*t*t-1) >= 1, 'cap count')
    return m


def projected_count(d, t):
    # Project the open cap to the orthogonal unit sphere. The new dot
    # product is <= r: (H-uv)/sqrt((1-u²)(1-v²)) decreases separately
    # for u,v >= t > H. A pole excludes all other points. For r >= 0
    # apply (x+1)(x-r), with constant coefficient 1/(d-1)-r.
    r = (H-t*t)/(1-t*t)
    check(H < t and 0 <= r < F(1, d-1), 'projection domain')
    p = [-r, 1-r, 1]
    c = expand(p, gegen(d-1, 2))
    check(min(c) >= 0 and c[0] > 0, 'projection LP')
    return int(sum(c)/c[0])


def positive_cap(d, floor):
    t = {5: F(77, 100), 6: F(7, 10), 7: F(87, 100)}[d]
    m = cap_limit(t) if 2*t*t > 1 else projected_count(d, t)
    _, w, support, _ = grid(d, 10, steps=9, allowance=(t, F(1, 1000)))
    p, a = continuous(d, w, -t)
    cost = up(majorant(bernstein(p, -1, -t)))
    x = max((x for x in support if x < -t), key=lambda x: ev(p, x))
    check(0 < ev(p, x) <= cost, 'strictly positive cap witness')
    charged = (ev(p, 1)+m*cost)/a
    check(floor <= charged < floor+1, 'positive cap bound')
    print('  cap P coefficients', *expand(p, gegen(d, 10)))
    print(f'  positive at {x}, t0={t}, M={m}, max <= {cost}, charged={charged}, floor={int(charged)}')


def probe(d, mass, floor):
    # For every strict threshold, check the cumulative mass just below each
    # jump against the Cauchy count. This includes simultaneous nested cuts.
    cumulative = 0
    for t, x in sorted(mass.items()):
        if t >= -H:
            break
        cumulative += x
        if 2*t*t > 1:
            check(cumulative <= 1//(2*t*t-1), 'nested cap cut')
        elif (H-t*t)/(1-t*t) < F(1, d-1):
            check(cumulative <= projected_count(d, -t), 'projected count')
    print(f'd={d} zero first moment and nested cap cuts feasible')
    positive_cap(d, floor)
    _, w, _, _ = grid(d, 10, left=-H, even=True, steps=7)
    p, a = continuous(d, w, -H)
    # Every point has one opposite. All other inner products lie in [-H,H].
    anti = 2*ev(p, 1)/a
    check(not any(p[1::2]) and 2*(anti//2) == {5: 42, 6: 72, 7: 126}[d], 'antipodal LP')
    print('  antipodal N <=', 2*(anti//2), 'from', anti)
    for t in (F(87, 100), F(77, 100), F(73, 100)):
        m = cap_limit(t)
        lower, w, _, price = grid(d, 10, cap=(t, m), steps=7)
        p, a = continuous(d, w, -t)
        cost = max(0, up(majorant(bernstein(p, -1, -t))))
        ratio = (ev(p, 1)+m*cost)/a
        check(floor <= lower <= ratio < floor+1, 'cap sandwich')
        print(f'  t0={t} M={m} grid price={price} compensated={ratio} floor={int(ratio)}')
    # Drop the cap restriction during optimization, then charge for it.
    # Each exceptional unordered pair adds at most 2*cost to the sum,
    # so 2*pairs*cost >= n²*a - n*p(1).
    for t in (F(73, 100), F(7, 10), F(3, 5)):
        _, w, _, _ = grid(d, 10, left=-t, steps=8)
        p, a = continuous(d, w, -t)
        gap = ev(p, 1)/a
        cost = max(0, up(majorant(bernstein(p, -1, -t))))
        print(f'  forbid [-1,-{t}): N <= {gap} floor={int(gap)}')
        if not cost:
            continue
        if 2*t*t > 1:
            m = cap_limit(t)
            charged = gap+m*cost/a
            check(charged >= floor, 'charged cap')
            print(f'    cap max <= {cost}, charged={charged}, floor={int(charged)}')
        for n in {5: (44, 45, 46), 6: (80, 82), 7: (138, 140)}[d]:
            if n > gap:
                pairs = ceil(n*(n*a-ev(p, 1))/(2*cost))
                print(f'    N={n}: at least {pairs} unordered pairs with dot < -{t}')


def main():
    floors = {3: 13, 4: 25, 5: 46, 6: 82, 7: 140, 8: 240, 9: 380, 10: 595, 24: 196560}
    for d, target in floors.items():
        _, _, _, c, p = witness(d)
        ratio = sum(c)/c[0]
        check(int(ratio) == target, 'LP floor')
        print(f'd={d} D={len(p)-1} f(1)/f0={ratio} floor={target}')
        print('  P coefficients', *c)
        if d == 8:
            e8(p)
        if d in (8, 24):
            mass = ({-1: 1, -H: 56, 0: 126, H: 56} if d == 8 else
                    {-1: 1, -H: 4600, -H/2: 47104, 0: 93150, H/2: 47104, H: 4600})
            mass = {F(t): F(x) for t, x in mass.items()}
            lower = 1+sum(mass.values())
            check(lower == target and all(ev(p, t) == 0 for t in mass), 'sharp dual')
        else:
            lower, _, mass, _ = grid(d, 30 if d == 3 else 11, steps=6 if d == 3 else 7)
        k = all_degrees(d, mass)
        check(target <= lower <= ratio, 'optimal integer LP bound')
        print(f'  all-degree LP obstruction >= {int(10**6*lower)}/1000000, tail from k={k}')
        if d in (5, 6, 7):
            probe(d, mass, target)
    print('PASS exact expansions, signs, floors, E8, dual moments, cuts and cap probes')


if __name__ == '__main__':
    main()
