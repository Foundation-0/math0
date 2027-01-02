#!/usr/bin/env python3
"""Exact independent regressions for the four-pillar audit. No external inputs."""
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial


def check(condition, label):
    if not condition:
        raise ArithmeticError(label)


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def tr(A):
    return [list(col) for col in zip(*A)]


def times(c, A):
    return [[c*x for x in row] for row in A]


def add(A, B):
    return [[x+y for x, y in zip(a, b, strict=True)] for a, b in zip(A, B, strict=True)]


def sub(A, B):
    return add(A, times(-1, B))


def mul(A, B, *more):
    cols = tr(B)
    C = [[sum(x*y for x, y in zip(r, c, strict=True)) for c in cols] for r in A]
    return mul(C, *more) if more else C


def mod2(A):
    return [[v % 2 for v in row] for row in A]


def det(A):
    """Fraction-free integer elimination with checked divisions."""
    B = [row[:] for row in A]
    n = len(B)
    if not n:
        return 1
    sign = last = 1
    for k in range(n-1):
        r = next((i for i in range(k, n) if B[i][k]), None)
        if r is None:
            return 0
        if r != k:
            sign = -sign
            B[k], B[r] = B[r], B[k]
        pivot = B[k][k]
        for i in range(k+1, n):
            for j in range(k+1, n):
                val = B[i][j]*pivot - B[i][k]*B[k][j]
                B[i][j], rem = divmod(val, last)
                check(rem == 0, ('inexact determinant division', i, j, last))
        last = pivot
    return sign*B[-1][-1]


def binary_lift(A):
    """Encode a+b*eta as a+2*b and act on (constant, linear) over F2."""
    lo = mod2(A)
    hi = [[v >> 1 for v in row] for row in A]
    return [r + [0]*len(A) for r in lo] + [a+b for a, b in zip(hi, lo)]


def binary_product(*args):
    return mod2(mul(*args))


def dual_relations(F, V, D, H):
    zero = times(0, D)
    M = binary_product
    return (M(F, V) == zero, M(D, F) == zero, M(V, D) == zero,
            M(F, D, V) == mod2(add(D, H)), M(D, D) == M(H, D),
            M(D, D, D) == zero)


def test_operators():
    M = binary_product
    F, V, D, H = map(binary_lift, ([[1, 0], [2, 0]], [[0, 0], [0, 1]],
                                    [[2, 1], [0, 0]], times(2, eye(2))))
    Z = times(0, H)
    check(all(dual_relations(F, V, D, H)), 'dual-number relations')
    check(M(V, F) == binary_lift([[0, 0], [2, 0]]) != Z, 'VF differs from FV')
    check(M(D, D) == binary_lift([[0, 2], [0, 0]]) != Z, 'nonzero square')
    check(M(H, H) == Z and all(M(X, H) == M(H, X) for X in (F, V, D)), 'central eta')
    check(M(F, F) == F and M(V, V) == V and V != Z, 'idempotents')
    check(det(sub(eye(4), V)) == 0, '1-V obstruction')
    # V(x)-V^2(x)=V(1) for x=sum_{i>=0} V^i(1). Test a full F2-linear basis.
    for i, j in product(range(4), repeat=2):
        X = times(0, H)
        X[i][j] = 1
        check(M(V, X, F) == M(V, V, X, F, F), 'Witt coefficient obstruction')
    check(all(dual_relations(Z, Z, H, H)) and H != Z, 'collapse need not kill eta')
    f, v, d, h = map(binary_lift, (
        [[0, 0, 0, 2], [0, 0, 0, 1], [0]*4, [0]*4],
        [[0]*4, [0]*4, [1, 0, 0, 0], [0]*4],
        [[0]*4, [1, 2, 0, 0], [0]*4, [0, 0, 1, 2]], times(2, eye(4))))
    check(dual_relations(f, v, d, h) == (True, True, True, False, True, True),
          'original partial test')
    error = mod2(sub(M(f, d, v), add(d, h)))
    check(error == binary_lift([[0]*4, [0]*4, [0, 0, 2, 0], [0, 0, 1, 0]]),
          'residual supported on b2')
    # Dropping scalar compatibility can leave a nonzero square even with V^2=0.
    fn, vn, dn = (times(0, eye(8)) for _ in range(3))
    for i in (0, 1):
        vn[3+i][i] = dn[5+i][3+i] = fn[1+i][5+i] = 1
    dn[7][0] = dn[2][7] = 1
    hn = mod2(add(M(fn, dn, vn), dn))
    check(all(dual_relations(fn, vn, dn, hn)) and M(vn, vn) == M(hn, hn) == times(0, dn)
          and M(fn, hn, vn) != times(0, dn) and M(dn, dn) != times(0, dn),
          'noncentral countermodel')
    # Enumerate nilpotent V and compatible F over dual numbers in rank two.
    mats = [binary_lift([list(x[:2]), list(x[2:])]) for x in product(range(4), repeat=4)]
    nils = [v for v in mats if M(v, v, v, v) == Z]
    check(len(nils) == 64, 'nilpotent census')
    for v, f in product(nils, mats):
        if M(f, v) == Z:
            sol = Z
            for _ in range(4):
                sol = mod2(add(M(f, sol, v), H))
            check(sol == H and M(sol, sol) == Z, 'nilpotent fixed point')
    scalars = [binary_lift([[x]]) for x in range(4)]
    for f, v, d in product(scalars, repeat=3):
        if all(dual_relations(f, v, d, scalars[2])):
            check(M(d, d) == times(0, d), 'commutative rank one')
    # The five equations permit a nonsquare-zero parameter.
    f, v, d, h = [[1, 0], [1, 0]], [[0, 0], [0, 1]], [[1, 1], [0, 0]], eye(2)
    check(all(dual_relations(f, v, d, h)[:-1]) and M(d, d, d) == d, 'h=1')
    # h=2 in Z/4 satisfies h^2=2h=0.
    check(mul([[1, 0], [2, 0]], v) != times(2, eye(2)), 'integral FV obstruction')
    n = [[0, 1], [0, 0]]
    z = times(0, n)
    check(all(dual_relations(z, n, z, z)) and M(n, n) != n, 'nonfaithfulness')
    # Right and left shifts tested on finitely supported vectors, without a cap.
    def shifted(word, j, x):
        for letter in reversed(word):
            if letter == 'F' and j == 0:
                return times(0, x)
            j += {'F': -1, 'V': 1, 'd': 0}[letter]
            x = M({'F': F, 'V': V, 'd': D}[letter], x)
        return x

    for j in range(12):
        check(shifted('FdV', j, eye(4)) == mod2(add(D, H))
              and shifted('V'*20, j, eye(4)) == V != Z and shifted('dd', j, eye(4)) != Z,
              'one-sided shift coefficients')


def test_witt():
    for p in (2, 3, 5, 7, 11, 13):
        # Integral data, p-typical ghosts. V raises length and F lowers it.
        a = [2, -1, 3, 1]

        def ghost(x):
            return [sum(p**i * x[i]**(p**(k-i)) for i in range(k+1)) for k in range(len(x))]

        g = ghost(a)
        check(ghost([0]+a) == [0]+[p*x for x in g], ('ghost FV', p))
        coords = []
        for k in range(4):
            x, rem = divmod(p - sum(p**j * coords[j]**(p**(k-j)) for j in range(k)), p**k)
            check(rem == 0, 'p times the Witt unit')
            coords.append(x)
        check([c % p for c in coords] == [0, 1, 0, 0], 'characteristic p base')
        check(ghost([0, 1, 0, 0]) == [0, p, p, p] != [p]*4, 'V(1)')
        F, V, D = [[p, 0], [0, 1]], [[1, 0], [0, p]], [[0, 0], [1, 0]]
        check(mul(F, V) == mul(V, F) == times(p, eye(2)) and mul(F, D, V) == D
              and mul(D, F) == times(p, mul(F, D)) and mul(V, D) == times(p, mul(D, V))
              and mul(D, D) == times(0, D), 'zero-commutator model')
        if p != 2:
            check(p - 2*((p-1)//2) == 1, 'odd-prime Bezout')
        # Unbounded shifts. Signed indices encode e_j (j>=0) and f_j
        # (encoded by -j<0), the latter of order p^j.
        def act(word, j, a=1):
            if j < 0:
                a %= p**(-j)
            for s in reversed(word):
                if s == 'V':
                    if j >= 0:
                        j += 1
                    else:
                        j -= 1
                        a *= p
                elif s == 'F':
                    if j > 0:
                        j -= 1
                        a *= p
                    elif j == -1:
                        a = 0
                    elif j < -1:
                        j += 1
                elif s == 'd':
                    if j > 0:
                        j = -j
                    else:
                        a = 0
                else:
                    raise ValueError(s)
                if j < 0:
                    a %= p**(-j)
            return (j, a) if a else (0, 0)

        for j in range(-10, 11):
            for left, right, factor in [('FV', '', p), ('FdV', 'd', 1), ('dF', 'Fd', p),
                                        ('Vd', 'dV', p), ('dd', '', 0)]:
                check(act(left, j) == act(right, j, factor), (p, j, left))
            for i in range(9):
                w = 'V'*i + 'F'*i
                check(act('d'+w, j, p**i) == act(w+'d', j, p**i), ('torsion', p, i, j))
                if j == 0 and i:
                    check(act('d'+w, 0, p**(i-1)) == (-i, p**(i-1))
                          and act(w+'d', 0) == (0, 0), ('sharp order', p, i))


# Polynomial coefficients are in increasing degree.
def convolution(a, b):
    c = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return c


def evaluate(a, x):
    u = 0
    for y in reversed(a):
        u = u*x+y
    return u


def polys(k):
    ps = [[1], [-1, 1]]
    while len(ps) <= k:
        nxt = convolution([-2, 1], ps[-1])
        for j, y in enumerate(ps[-2]):
            nxt[j] -= y
        ps.append(nxt)
    return ps[:k+1]


def rosati(a, edge=4):
    return [edge*x-y for x, y in zip(a, a[1:])]


def hankel(a, n):
    return [a[i:i+n] for i in range(n)]


def rising(x, n):
    val = Q(1)
    for k in range(n):
        val *= x+k
    return val


def test_hankel():
    B = [comb(2*i, i) for i in range(61)]
    C = [b//(i+1) for i, b in enumerate(B)]
    check(rosati(B) == [2*x for x in C[:-1]], 'Jeffreys bridge')
    ps = polys(18)
    for i, u in enumerate(ps):
        check(evaluate(u, 4) == 2*i+1, ('endpoint', i))
        for j, v in enumerate(ps):
            check(sum(c*C[k] for k, c in enumerate(convolution(u, v))) == int(i == j),
                  ('Catalan Gram', i, j))
    c, b = C, B
    prev = {}
    for m in range(13):
        a0, b0 = Q(1, 2), Q(2*m+3, 2)
        mass = comb(2*m+1, m)
        mom = Q(mass)
        for k, x in enumerate(c):
            check(x == mom, ('beta moment', m, k))
            mom *= 4*(a0+k)/(a0+b0+k)
        gram = Q(1)
        for d in range(15):
            n = d+1
            dc, db = det(hankel(c, n)), det(hankel(b, n))
            pred = Q(1)
            for j in range(1, m+1):
                pred *= Q(factorial(j-1)*factorial(2*d+2*j+1),
                          factorial(2*j-1)*factorial(2*d+j+1))
            gram *= (mass * 16**d * factorial(d) * rising(a0, d)*rising(b0, d)
                     / (rising(a0+b0, 2*d)*rising(a0+b0+d-1, d)))
            check(dc == pred == gram > 0, ('Hankel vs product and Jacobi norms', d, m))
            check(db == (2**n*prev[n] if m else 2**d), ('doubling', d, m))
            if m == 1:
                check(dc == evaluate(ps[n], 4), ('Christoffel', n))
            if m == 2:
                check(dc == comb(2*d+5, 3), ('second shift', d))
            prev[n] = dc
        c, b = rosati(c), rosati(b)
    check(det(hankel(B, 1)) != 2*det(hankel(C, 1)), 'illegal m=0 shortcut')
    inv1 = [Q(b, 2) for b in B]
    inv2 = [x+4**k for k, x in enumerate(inv1)]
    check(rosati(inv1) == rosati(inv2) == C[:-1] and inv1[0] != inv2[0], 'ambiguous inverse')
    for seq, expected in ((C, [Q(2999, 1000), Q(2471, 500), Q(2997, 500), Q(-557, 200)]),
                          (B, [Q(1999, 1000), Q(1983, 500), Q(931, 125), Q(1021, 125), Q(-1902, 25)])):
        leak = [1000*x+5**k for k, x in enumerate(seq)]
        for n, target in enumerate(expected, 1):
            check(det(hankel(leak, n)) > 0 and
                  Q(det(hankel(rosati(leak), n)), 1000**n) == target, ('support leak', n))
    check([det(hankel(rosati(C, 3), n)) for n in range(1, 4)] == [2, 1, -1], 'mis-shift')


def test_ising():
    # Reconstruct the four open boxes by actual subsets. Each selected
    # vertex has six incident lattice edges, including edges to the exterior.
    G = [[0]*(3*k+1) for k in range(4)]
    for weight, size, edges in [(10, 1, []), (-15, 2, [(0, 1)]),
                                (3, 3, [(0, 1), (1, 2)]),
                                (3, 4, [(0, 1), (1, 2), (2, 3), (3, 0)])]:
        q = [[0]*(3*k+1) for k in range(4)]
        for spin in product(range(2), repeat=size):
            k = sum(spin)
            if k <= 3:
                q[k][3*k - sum(spin[i]*spin[j] for i, j in edges)] += 1
        # Q(t) H(t) = t Q'(t)
        H = [[0]]
        for k in range(1, 4):
            h = [k*x for x in q[k]]
            for j in range(1, k):
                h = [x-y for x, y in zip(h, convolution(q[j], H[k-j]), strict=True)]
            H.append(h)
            G[k] = [x-weight*y for x, y in zip(G[k], h)]
    check(G[1:] == [[0]*3+[-1], [0]*5+[-6, 7], [0]*7+[-45, 108, -64]], 'box sums')
    for n, expected in enumerate(([1, 1, 1], [3, 6, 9, 8, 7], [10, 30, 60, 85, 105, 84, 64]), 1):
        rhs = [comb(2*n, n)//2]+[0]*(3*n)
        for k in range(1, n+1):
            for j, v in enumerate(G[k]):
                rhs[j] += comb(2*n, n+k)*v
        factor = [(-1)**i*comb(n, i) for i in range(n+1)]
        check(convolution(factor, expected) == rhs, ('Ising transform', n))
    # At y=0 reduce (2+z+1/z)^n in Q[z]/(z^volume+1) and trace.
    # Multiplication by z^k has trace zero unless volume divides k.
    def zero_trace(n, volume):
        return Q(sum((-1)**abs(k//volume)*comb(2*n, n+k)
                     for k in range(-n, n+1) if k % volume == 0), 2)

    pal = [zero_trace(n, (2*n+1)**3) for n in range(1, 37)]
    seq = [comb(2*k, k)//(k+1) for k in range(50)]
    for n in range(1, 17):
        check(seq[0] == pal[n-1] == comb(2*n-1, n-1), ('Ising specialization', n))
        for d in range(8):
            check(det(hankel(seq, d+1)) == det(hankel(pal[n-1:], d+1)), ('Pal minor', n, d))
        seq = rosati(seq)
    check(det(hankel(pal, 2)) == 1 != pal[1] and zero_trace(27, 27) == pal[26]-1,
          'scalar vs minor and finite-volume alias')


def test_pc():
    for L, P in enumerate(polys(24)[1:], 1):
        I = eye(L)
        D = eye(L)
        J = times(2, I)
        J[0][0] = 1
        S = eye(L)
        for i in range(1, L):
            S[i][i] = (-1)**i
            D[i][i-1] = -1
            J[i-1][i] = J[i][i-1] = 1
        R = I[::-1]
        H = mul(tr(D), D)
        check(H == mul(S, R, J, R, S), ('PC conjugacy', L))
        green = [[min(i, j)+1 for i in range(L)] for j in range(L)]
        check(mul(H, green) == I and det(H) == 1 and
              -2*P[1] == L*(L+1)*P[0] and
              2*sum(green[i][i] for i in range(L)) == L*(L+1), ('Green trace', L))
        # L+1 distinct evaluations certify a degree <= L equality for each L.
        for x in range(4-L, 5):
            check(det(sub(times(x, I), H)) == evaluate(P, x), ('charpoly', L, x))
        check(evaluate(P, 4) == 2*L+1, ('4I-H', L))
        # Clear q^-L after x = 2+q+1/q.
        lifted = [0]*(2*L+1)
        for i, c in enumerate(P):
            for j in range(2*i+1):
                lifted[L-i+j] += c*comb(2*i, j)
        check(lifted == [1]*(2*L+1), ('cyclotomic identity', L))
        # Exact energy decrement at alpha=1/2 multiplied by four.
        B = times(2, I)
        T = sub(B, H)
        drop = sub(times(4, H), mul(T, H, T))
        check(drop == mul(H, sub(times(4, I), H), H), 'Lyapunov factorization')
        for n in range(1, L+1):
            check(det([r[:n] for r in drop[:n]]) > 0, ('strict endpoint', L, n))
        if L == 1:
            check(H == [[1]] and mul(sub(I, H), sub(I, H)) == [[0]], 'L1 alpha=1')
            check(sub(I, times(2, H)) == [[-1]], 'neutral finite endpoint')
            check(H[0][0]*green[0][0] == 1 != 3, 'wrong cotangent condition number')
        else:
            check(det([r[:2] for r in sub(times(2, I), H)[:2]]) < 0, 'unstable alpha=1')
        if L == 2:
            non_eq = sub(times(2, D), I)
            check(mul(tr(non_eq), non_eq) == [[5, -2], [-2, 1]] != H, 'different gain')
        if L == 6:
            D2 = sub(times(2, D), I)
            for A, eq in ((H, True), (mul(tr(D2), D2), False)):
                e = [[(-1)**i] for i in range(L)]
                values = []
                for _ in range(11):
                    values.append(Q(mul(tr(e), A, e)[0][0], 2))
                    e = sub(e, times(Q(2, 5), mul(A, e)))
                if eq:
                    check(values[0]//values[-1] == 6715, 'equilibrated ratio')
                    check(all(x > y for x, y in zip(values, values[1:]))
                          and values[0] > 100*values[-1], 'equilibrated energy')
                else:
                    check(values[-1]//values[0] == 39955982 and values[-1] > 10**6*values[0], 'gain two energy')
    # Alpha=3/5 is strictly stable at L=2 but violates the all-depth bound.
    two = [[2, -1], [-1, 1]]
    margin = sub(times(10, eye(2)), times(3, two))
    check(margin[0][0] > 0 and det(margin) > 0 and evaluate(polys(5)[5], Q(10, 3)) < 0,
          'finite vs all-depth step')
    check(det([[4-5, 0], [0, 4-6]]) > 0, 'positive endpoint determinant is insufficient')


def test_projectors():
    I, U = eye(2), eye(2)[::-1]
    P = times(Q(1, 2), sub(I, U))
    v = [[Q(2, 3)], [Q(2, 3)], [Q(1, 3)]]
    swap = [[int(i == 3*(j % 3)+j//3) for j in range(9)] for i in range(9)]
    for A in (P, mul(v, tr(v)), times(Q(1, 2), sub(eye(9), swap)), times(0, I), I):
        E = eye(len(A))
        check(mul(A, A) == A == tr(A), 'orthogonal projector')
        for x, y in [(0, 0), (1, 0), (2, 0), (1, -1), (Q(2, 5), Q(-4, 5)),
                     (Q(3, 5), 0), (Q(-7, 20), 0)]:
            X, Y = sub(E, times(x, A)), times(-y, A)
            gram = add(mul(tr(X), X), mul(tr(Y), Y))
            check(gram == add(E, times(x*x+y*y-2*x, A)) and mul(tr(X), Y) == mul(tr(Y), X),
                  'complex gate Gram')
            check((gram == E) == (A == times(0, E) or (1-x)**2+y*y == 1), 'zero projector')
    check(mul(sub(eye(3), mul(v, tr(v))), v) == times(0, v), 'sink')
    check(Q(13427, 10) < Q(27, 20)**24 < Q(13428, 10), 'fixed-direction growth')
    check(mod2(sub(I, U)) != times(0, I) == binary_product(sub(I, U), sub(I, U)),
          'char two swap')
    # r=(1,1,1), signature (-,+,+). T=I+omega*A over Q[omega].
    A = [[-1, 1, 1] for _ in range(3)]
    G = eye(3)
    G[0][0] = -1
    check(mul(A, A) == A and mul(tr(A), G) == mul(G, A) and A != tr(A),
          'indefinite projection')
    # (I+omega*A)(X+omega*Y)=(X-AY)+omega*(Y+AX-AY)
    X, Y = eye(3), times(0, A)
    for i in range(1, 7):
        X, Y = sub(X, mul(A, Y)), add(Y, mul(A, sub(X, Y)))
        if i == 1:
            check(sum(x*x-x*y+y*y for x, y in zip(tr(X)[0], tr(Y)[0])) == 5,
                  'Euclidean norm counterexample')
        check((X == eye(3) and Y == times(0, A)) == (i == 6), 'sixth root')
        check(add(sub(mul(tr(X), G, X), mul(tr(Y), G, X)), mul(tr(Y), G, Y)) == G
              and mul(tr(X), G, Y) == mul(tr(Y), G, X), 'Eisenstein isometry')


# Chord weights in the defining representations. A monomial is exponent -> coefficient.
def chord_links(word):
    return [(word.index(c), word.rindex(c)) for c in sorted(set(word))]


def chord_loops(links, state, symplectic):
    """Follow individual index lines. Each step alternates a chord and a trace link."""
    # At site j the row has label 2*j and the column 2*j+1.
    legs = 4 * len(links)
    edges = {}
    for (u, v), mark in zip(links, state):
        a, b, c, d = 2*u, 2*u+1, 2*v, 2*v+1
        pairs = {'P': ((a, d), (c, b)), 'T': ((a, c), (b, d)), 'I': ((a, b), (c, d))}
        for i, j in pairs[mark]:
            twist = int(symplectic and mark == 'T')
            edges[i] = (j, twist)
            edges[j] = (i, -twist)  # reversing an oriented J gives -J
    seen = set()
    loops = phase = 0
    for first in range(legs):
        if first in seen:
            continue
        loops += 1
        i = first
        while i not in seen:
            j, power = edges[i]
            seen.update((i, j))
            phase += power  # J^{-1} = -J
            i = (j + (1 if j % 2 else -1)) % legs
        check(i == first and phase % 2 == 0, 'closed index line with even J count')
    return loops, (-1 if phase % 4 else 1)


def chord_polynomial(word, series, deframed=True):
    """Expand all local tensors, including the scalar 1T subtraction, before summing."""
    links = chord_links(word)
    k = len(links)
    letters = 'PI' if series == 'sl' else 'PTI' if deframed else 'PT'
    value = {}
    for state in product(letters, repeat=k):
        loops, sign = chord_loops(links, state, series == 'sp')
        # Scalar part of sl is -1/N in the raw tensor and -N after deframing.
        erase = {'sl': {1 if deframed else -1: -1}, 'so': {0: 1, 1: -1},
                 'sp': {0: -1, 1: -1}}[series]
        coeff = Q(sign * (-1)**state.count('T'), 1 if series == 'sl' else 2**k)
        part = {loops - 1: coeff}  # normalized trace
        for _ in range(state.count('I')):
            new = {}
            for e, a in part.items():
                for h, b in erase.items():
                    new[e+h] = new.get(e+h, 0) + a*b
            part = new
        for e, a in part.items():
            value[e] = value.get(e, 0) + a
    return {e: a for e, a in value.items() if a}


def chord_value(poly, n):
    return sum(a * Q(n)**e for e, a in poly.items())


def chord_direct_sp(word, n):
    """Independent matrix-index sum using J = diag(J2,...), with no loop counting."""
    links = chord_links(word)

    def form(i, j):
        if i ^ 1 != j:
            return 0
        return 1 if i % 2 == 0 else -1

    # Entries of twice the deframed split tensor, all integers.
    tensor = {}
    for a, b, c, d in product(range(n), repeat=4):
        tensor[a, b, c, d] = (int(a == d and b == c) - form(a, c)*form(b, d)
                              - (n+1)*int(a == b and c == d))
    total = 0
    for indices in product(range(n), repeat=len(word)):
        indices += (indices[0],)
        term = 1
        for u, v in links:
            term *= tensor[indices[u], indices[u+1], indices[v], indices[v+1]]
            if not term:
                break
        total += term
    return Q(total, n * 2**len(links))


def test_chords():
    # Recover the indices from all pairings independently of the word labels.
    def pairings(vertices):
        if not vertices:
            yield ()
        else:
            for k in range(1, len(vertices)):
                for tail in pairings(vertices[1:k]+vertices[k+1:]):
                    yield ((vertices[0], vertices[k]),) + tail

    diagrams = sorted({min(tuple(sorted(tuple(sorted(((u+s) % 8, (v+s) % 8)))
                                        for u, v in pairs)) for s in range(8))
                       for pairs in pairings(tuple(range(8)))})
    words = ('ABABCDCD', 'ABACBDCD', 'ABCADBCD')
    check(len(diagrams) == 18 and [tuple(chord_links(w)) for w in words] ==
          [diagrams[j] for j in (11, 12, 15)], 'rotation representatives')
    check([chord_links(w) for w in words] == [
        [(0, 2), (1, 3), (4, 6), (5, 7)], [(0, 2), (1, 4), (3, 6), (5, 7)],
        [(0, 3), (1, 5), (2, 6), (4, 7)]], 'D11 D12 D15 convention')
    expected = {
        'sl': ((1, 0, -2, 0, 1), (1, 0, -1), (0, 0, 2, 0, -2)),
        'so': ((4, -12, 13, -6, 1), (-4, 8, -5, 1), (-12, 36, -37, 15, -2)),
    }
    z = {}
    for series in ('sl', 'so', 'sp'):
        weights = [chord_polynomial(w, series) for w in words]
        for poly, row in zip(weights, expected['sl' if series == 'sl' else 'so']):
            target = {e: Q(((-1)**e if series == 'sp' else 1)*a,
                           1 if series == 'sl' else 16) for e, a in enumerate(row) if a}
            check(poly == target, ('chord coefficients', series, row, poly))
        combined = {}
        for factor, poly in zip((1, -1, Q(1, 2)), weights):
            for e, a in poly.items():
                combined[e] = combined.get(e, 0) + factor*a
        z[series] = {e: a for e, a in combined.items() if a}
        check(chord_polynomial('AABCBC', series) == {}, ('1T', series))
    check(z['sl'] == {}, 'all-N defining sl annihilation')
    for series, sign in (('so', 1), ('sp', -1)):
        check(z[series] == {e: Q(a*sign**e, 32) for e, a in enumerate((4, -4, -1, 1))},
              ('orthogonal or symplectic z4 polynomial', series))
    for n in (2, 4):
        for w in words:
            check(chord_direct_sp(w, n) == chord_value(chord_polynomial(w, 'sp'), n),
                  ('symplectic matrix-index contraction', w, n))
    for n, expected_z in ((1, 0), (2, 0), (-2, 0), (5, Q(21, 8)), (-4, Q(-15, 8)),
                          (6, 5), (7, Q(135, 16)), (-6, -7)):
        check(chord_value(z['sp' if n < 0 else 'so'], abs(n)) == expected_z, ('z4', n))
    raw = [chord_value(chord_polynomial(w, 'sl', False), 2) for w in words]
    check(raw[0] - raw[1] + raw[2]/2 == Q(45, 32), 'raw sl2 counterexample')
    check(chord_value(chord_polynomial('AA', 'sp', False), 6) ==
          -chord_value(chord_polynomial('AA', 'so', False), -6) == Q(7, 2),
          'odd degree negative dimension sign')
    cross = [chord_value(chord_polynomial('ABAB', s), n) for s, n in (('so', 7), ('sp', 6))]
    check(cross == [Q(-15, 2), -14], 'B3 and C3 defining chord weights split by degree two')


# Vogel parameters and the Casimir of Sym^2(ad).
def _exceptional_traces(pairs, positive, cartan, h, spectrum):
    """Trace recursion on weight spaces, independent of the character formula.

    Use integral Gram matrix max(h)*(alpha_i,alpha_j). For each positive root
    group weights into lines modulo that root and sum strictly higher weights.
    """
    from collections import defaultdict

    weights = list(pairs)
    labels = [tuple(s*sum(x*y for x, y in zip(row, w)) for s, row in zip(h, cartan))
              for w in weights]
    diag = [sum(x*(y+2*s) for x, y, s in zip(w, lab, h)) for w, lab in zip(weights, labels)]
    # Store only non-singleton lines. The iteration below also works if there are gaps.
    chains = []
    for root in positive:
        j = next(i for i, x in enumerate(root) if x)
        groups = defaultdict(list)
        for i, w in enumerate(weights):
            k = w[j] // root[j]
            key = tuple(a-k*b for a, b in zip(w, root)) if k else w
            groups[key].append((k, i))
        for group in groups.values():
            if len(group) > 1:
                chains.append([(i, 2*sum(a*b for a, b in zip(root, labels[i])))
                               for k, i in sorted(group, reverse=True)])
    M = [pairs[w] for w in weights]
    for j in range(1, 7):
        nxt = [x*y for x, y in zip(diag, M)]
        for chain in chains:
            acc = 0
            for i, coeff in chain:
                nxt[i] += acc
                acc += coeff*M[i]
        M = nxt
        check(sum(M) == sum(m*(x*max(h))**j for x, m in spectrum.items()),
              ('exceptional weight-space recursion', len(weights), j))


def _root_spectrum(series, rank):
    """Weyl alternation using just the Dynkin diagram, independent of Vogel."""
    from collections import Counter
    from itertools import combinations_with_replacement

    r = rank
    # Half squared lengths in integer units. Normalize long roots to length^2 2.
    h = [1] * r
    if series == "B":
        h = [2] * (r - 1) + [1]
    elif series == "C":
        h[-1] = 2
    elif series == "F":
        h = [2, 2, 1, 1]
    elif series == "G":
        h = [1, 3]
    ix = range(r)
    cartan = [[2 * (i == j) for j in ix] for i in ix]
    for j in range(1, r):
        i = j - 1
        if j == r - 1 and series in ("D", "E"):
            i = r - 3 if series == "D" else 2
        bond = max(h[i], h[j])
        cartan[i][j] = -(bond // h[i])
        cartan[j][i] = -(bond // h[j])

    def labels(w):
        return [sum(a * b for a, b in zip(row, w)) for row in cartan]

    def casimir(w, shifted):
        return Q(sum(i * (j + 1) * s for i, j, s in zip(w, shifted, h)), max(h))

    # Orbit closure of the simple roots. Coordinates are in that basis.
    roots = [tuple(int(i == j) for i in ix) for j in ix]
    seen = set(roots)
    for root in roots:
        for j, val in enumerate(labels(root)):
            ref = root[:j] + (root[j] - val,) + root[j + 1:]
            if ref not in seen:
                seen.add(ref)
                roots.append(ref)
    positive = [w for w in roots if min(w) >= 0]
    check(2 * len(positive) == len(roots), "root signs")
    highest = max(positive, key=sum)
    c_adj = casimir(highest, [v + 1 for v in labels(highest)])
    weights = roots + [(0,) * r] * r
    pairs = Counter(tuple(a + b for a, b in zip(x, y))
                    for x, y in combinations_with_replacement(weights, 2))
    # Fold rho+weight into the dominant chamber with the Weyl sign.
    irreps = Counter()
    for weight, mult in pairs.items():
        w = list(weight)
        shifted = [v + 1 for v in labels(w)]
        while 0 not in shifted:
            v = min(shifted)
            if v > 0:
                irreps[tuple(w)] += mult
                break
            j = shifted.index(v)
            w[j] -= v
            shifted = [a - v * cartan[i][j] for i, a in enumerate(shifted)]
            mult = -mult
    spectrum = Counter()
    for w, mult in irreps.items():
        if not mult:
            continue
        shifted = [v + 1 for v in labels(w)]
        dim = Q(1)
        for root in positive:
            coeff = [s * a for s, a in zip(h, root)]
            dim *= Q(sum(a * b for a, b in zip(coeff, shifted)), sum(coeff))
        check(mult > 0 and dim.denominator == 1, "Weyl multiplicity and dimension")
        spectrum[casimir(w, shifted)] += mult * dim
    if series in ('G', 'F', 'E'):
        _exceptional_traces(pairs, positive, cartan, h, spectrum)
    return len(weights), c_adj, dict(spectrum)


def _deligne_beta(u, k):
    """Specialize only after cancelling consecutive denominators."""
    u = Q(u)
    t, c = 3 * (u - 2), 2 * u - 4
    if k == 1:
        return 30 * u - 122 + 120 / u
    y = 90 * (u - 2)**2 * (3 * u - 5) * (3 * u - 8) / (u**2 * (u + 2))
    if k == 2:
        return y
    y *= 2 * t - (2 * k - 1) * u
    for j in range(3, k + 1):
        h = Q(2, 3) if j == 3 else t - 2 - (j - 2) * u
        y *= ((2 * t - (j - 2) * u) * (t + c - (j - 2) * u) * h
              / (-j * u * (-2 - (j - 1) * u) * (c - (j - 1) * u)))
    return y


def _vogel_spectrum(params):
    """Generic Y2 multiplicities, with merged channels at A1 and D4."""
    a, b, c = map(Q, params)
    t, q = a + b + c, a * b * c
    if not t or not q or 2 * t in (a, b, c):
        raise ValueError("undefined normalized trace")
    d = (a - 2 * t) * (b - 2 * t) * (c - 2 * t) / q
    spec = {Q(0): Q(1)}
    doubled = None
    for x, y, z in ((a, b, c), (b, c, a), (c, a, b)):
        if x in (y, z):
            if sorted((a, b, c)) not in ([-2, 2, 2], [-2, 4, 4]):
                raise ValueError("unspecified collision")
            doubled = 4 * t - 2 * x
            continue
        size = (-d * t * (2 * t - 3 * x) * (t + y) * (t + z)
                / (x * (2 * t - x) * (x - y) * (x - z)))
        if size:
            spec[4 * t - 2 * x] = size
    if doubled is not None:
        rest = d * (d + 1) / 2 - sum(spec.values())
        if rest:
            spec[doubled] = rest
    return d, 2 * t, spec


def _trace_tests(params, data):
    d, adj, spec = data
    a, b, c = map(Q, params)
    p, q, t = a * b + a * c + b * c, a * b * c, a + b + c
    check(sum(spec.values()) == Q(d * (d + 1), 2), "symmetric dimension")
    x2 = (2*t-a)*(2*t-b)*(2*t-c)*(t+a)*(t+b)*(t+c) / q**2
    check(x2 == Q(d * (d - 3), 2), "alternating complement")
    moments = tuple(sum(m * (x / adj)**k for x, m in spec.items()) / d
                    for k in range(1, 5))
    check(moments == (d + 2, 2*d + 9, 4*d + 33, 8*d + 105 - 3*p/t**2 - 3*q/t**3),
          "symmetric Casimir traces " + str(params))
    return moments


def test_vogel():
    points = {("G", 2): (-2, Q(10, 3), Q(8, 3)), ("F", 4): (-2, 5, 6),
              ("E", 6): (-2, 6, 8), ("E", 7): (-2, 8, 12), ("E", 8): (-2, 12, 20)}
    for r in range(1, 9):
        points["A", r] = (-2, 2, r + 1)
        if r >= 2:
            points["B", r] = (-2, 4, 2*r - 3)
            points["C", r] = (-2, 1, r + 2)
        if r >= 3:
            points["D", r] = (-2, 4, 2*r - 4)
    actual, moments = {}, {}
    for name, params in points.items():
        data = _root_spectrum(*name)
        check(data == _vogel_spectrum(params), "root vs Vogel " + str(name))
        actual[name] = data
        moments[name] = _trace_tests(params, data)
    check(actual["B", 2] == actual["C", 2] and actual["A", 3] == actual["D", 3],
          "low-rank identifications")
    check(actual["A", 1] == _vogel_spectrum((-2, Q(8, 3), Q(4, 3))), "A1 on Deligne line")
    check(actual["B", 3] == (21, 10, {0: 1, 24: 168, 12: 35, 14: 27})
          and actual["C", 3] == (21, 8, {0: 1, 20: 126, 14: 90, 6: 14}),
          "different spectra at dimension 21")
    check(moments["B", 3] == (23, 51, 117, Q(34227, 125))
          and moments["C", 3] == (23, 51, 117, Q(8793, 32)), "quartic split")
    check(_vogel_spectrum((-2, 7, 11))[0] == Q(1275, 11), "non-Lie dimension")
    check([sum(m*x for x, m in actual[name, 3][2].items()) for name in ("B", "C")]
          == [4830, 3864], "raw first traces")
    for pt in [(-2, 7, 11), (33, -6, 21), (3, 5, -1), (-2, 3, 7)]:
        _trace_tests(pt, _vogel_spectrum(pt))
    for singular in [(0, 1, 2), (-3, 1, 2), (-2, 1, 2), (1, 1, 3)]:
        try:
            _vogel_spectrum(singular)
        except ValueError:
            continue
        check(False, "accepted undefined generic evaluation")

    nonintegral, bad_three, rest = {}, {}, []
    for u in range(3, 121):
        if 120 % u:
            continue
        params = (-2, u, 2*u - 4)
        data = _vogel_spectrum(params)
        _trace_tests(params, data)
        d, adj, spec = data
        check(d == _deligne_beta(u, 1) == _deligne_beta(Q(4, u), 1), "Deligne dimension")
        ya, yb = spec[2*adj + 4], _deligne_beta(u, 2)
        check(yb == spec[2*adj - 2*u] and len(spec) == 3, "Deligne Y2")
        y3b = _deligne_beta(u, 3)
        if ya.denominator != 1 or yb.denominator != 1:
            check(ya.denominator == yb.denominator, "paired denominators")
            nonintegral[u] = yb.denominator
        elif y3b.denominator != 1 or y3b < 0:
            bad_three[u] = y3b
        else:
            rest.append(u)
        if u == 20:
            t, c = adj / 2, params[2]
            y3a = ya * (2*t+10)*(2*t+2)*(t+u+2)*(t+c+2) / (6*(2*t+6)*(u+4)*(c+4))
            check((d, ya, yb, y3a) == (484, 107892, 9477, 14912073), "u=20")
    check(nonintegral == {15: 17, 24: 13, 30: 2, 60: 31, 120: 61}
          and bad_three == {20: -30888, 40: Q(-13658435, 41)}
          and rest == [3, 4, 5, 6, 8, 10, 12], "Deligne finite screen")
    rows = {3: [8, 8, 1, 0], 4: [28, 105, 56, 2, 0], 5: [52, 324, 273, 26, 0],
            6: [78, 650, 650, 78, 1, 0], 8: [133, 1539, 1463, 0, 0],
            10: [190, 2640, 1520, -1045, -57, 0],
            12: [248, 3875, 0, -3875, -248, -1, 0]}
    for u, row in rows.items():
        check([_deligne_beta(u, k) for k in range(1, len(row)+1)] == row,
              "specialization after cancellation at u=" + str(u))


def test_source_arithmetic():
    # Arithmetic in C02/C03, without claims about spectral sequences or geometry.
    for p, bound in [(2, 23), (3, 719), (5, 4882799), (7, 226074357599)]:
        check(2*sum(p**k for k in range(1, 2*p))-2*p-1 == bound, 'stem bound')
    for p in (3, 5, 7, 11, 13):
        g = next(x for x in range(2, p) if len({pow(x, i, p) for i in range(p-1)}) == p-1)
        for k in range(1, 3*p):
            check((pow(g, k, p) == 1) == (2*k % (2*(p-1)) == 0), 'Adams congruence')
    candidates = [p for p in range(119, 720, 120) if all(p % j for j in range(2, p))]
    check(candidates == [239, 359, 479, 599, 719] and all(p % 3 == 2 for p in candidates),
          'prime list')
    check(190-133-1 == 56 and 133-7 == 126 and 248-8 == 240, 'numerical comparison')


def main():
    test_source_arithmetic()
    tests = [
        (test_operators, '1a  Full matrices, nilpotence, original failure, Witt obstruction'),
        (test_witt, '1b  p-typical ghosts and sharp commutator order, i=0..8'),
        (test_hankel, '2a  Catalan Gram, Hankel products and doubling, d=0..14 m=0..12'),
        (test_ising, '2b  Ising boxes, zero-temperature traces and shifted minors'),
        (test_pc, '3a  Jacobi conjugacy, characteristic polynomials and energy, L=1..24'),
        (test_projectors, '3b  Projector gates, Eisenstein form and characteristic two'),
        (test_chords, '4a  Symbolic defining weights, deframing and symplectic signs'),
        (test_vogel, '4b  33 root spectra, exceptional traces and 14 Deligne samples'),
    ]
    for test, label in tests:
        test()
        print('PASS', label)
    print('PASS repaired statements and countermodels | B3/C3 T4 = 34227/125, 8793/32')


if __name__ == '__main__':
    main()
