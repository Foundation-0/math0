#!/usr/bin/env python3
"""
tannakian_core.py - Exact-Q (zero-float) core framework for the
Higher-Degree Hodge-Riemann & Tannakian Standard-Conjecture Separation Lab.

Pure Python stdlib only: int, fractions.Fraction. ZERO floats anywhere.
All linear algebra (rank, kernel, image, LDL^T inertia, characteristic
polynomial, eigenvalues via exact rational root test) is exact over Q.

Conventions (stated once, used throughout):
  * Graded algebra A* = direct sum_{k=0}^{d} A^k over Q, COMMUTATIVE cup
    product (a "Lefschetz / Poincare-duality algebra" in the sense of
    Looijenga-Lunts; cup is symmetric in every degree so that all Hodge-
    Riemann forms are symmetric and non-vacuous).
  * Lefschetz operator L in A^1 acts by cup product: L : A^k -> A^{k+1}.
  * Poincare duality: perfect pairing S : A^k x A^{d-k} -> Q.
  * Hard Lefschetz (B): L^{d-2k} : A^k -> A^{d-k} is an isomorphism (k<=d/2).
  * Primitive P^k = ker( L^{d-2k+1} : A^k -> A^{d-k+1} ).
  * Hodge-Riemann form in degree k:
        Q_k(alpha,beta) = S( alpha * beta * L^{d-2k} )   (alpha,beta in A^k)
    Axiom (Hdg_k): (-1)^k * Q_k is positive definite on P^k.
    (k=1 is the classical Hodge index theorem on divisors;
     k=2 is the degree-2 / Gram_4 four-point relation.)
  * (D): A_alg = A throughout the laboratory table. The complementary-degree
    intersection pairings on A_alg have zero radical.
  * (W): the specified graded unital algebra endomorphism Phi sends L to qL,
    scales S by q^d, and has eigenvalues |alpha|^2 = q^(2k) on A^k.
  * (C): Lambda lies in the enriched correspondence algebra. The adjoined
    rank-one correspondences span all degree-minus-one maps by duality.
  * (Sp) the self-adjoint correspondence Jordan algebra is special (G_8 = 0).
"""
from fractions import Fraction as F

# ----------------------------------------------------------------------------
# Exact matrix utilities over Q (lists of lists of Fraction)
# ----------------------------------------------------------------------------

def zero_mat(r, c):
    return [[F(0) for _ in range(c)] for _ in range(r)]

def identity(n):
    return [[F(1) if i == j else F(0) for j in range(n)] for i in range(n)]

def mat_mul(A, B):
    r, k, c = len(A), len(B), len(B[0])
    out = zero_mat(r, c)
    for i in range(r):
        Ai = A[i]
        for t in range(k):
            a = Ai[t]
            if a == 0:
                continue
            Bt = B[t]
            oi = out[i]
            for j in range(c):
                oi[j] += a * Bt[j]
    return out

def mat_vec(A, v):
    return [sum(A[i][j] * v[j] for j in range(len(v))) for i in range(len(A))]

def mat_add(A, B):
    return [[A[i][j] + B[i][j] for j in range(len(A[0]))] for i in range(len(A))]

def mat_sub(A, B):
    return [[A[i][j] - B[i][j] for j in range(len(A[0]))] for i in range(len(A))]

def mat_scale(A, s):
    return [[A[i][j] * s for j in range(len(A[0]))] for i in range(len(A))]

def transpose(A):
    return [list(row) for row in zip(*A)]


def rectangular(rows, ncols):
    """Pad each row to ncols with zeros."""
    out = []
    for r in rows:
        rr = r[:] + [F(0)] * (ncols - len(r))
        out.append(rr[:ncols])
    return out


def flatten(M):
    return [M[i][j] for i in range(len(M)) for j in range(len(M[0]))]


def in_span(P, basis_ops):
    """Is matrix P in the Q-span of basis_ops (list of same-shape matrices)?
    Exact solve over Q."""
    if not basis_ops:
        return all(x == 0 for x in flatten(P))
    nrows = len(basis_ops)
    ncols = len(flatten(P))
    # build matrix whose columns are flattened basis ops; solve M x = flatten(P)
    cols = [flatten(B) for B in basis_ops]
    M = [[cols[c][r] for c in range(nrows)] for r in range(ncols)]
    b = flatten(P)
    return solve(M, b) is not None

def mat_pow(A, e):
    n = len(A)
    R = identity(n)
    for _ in range(e):
        R = mat_mul(R, A)
    return R

def rref(A):
    """Exact reduced row echelon form over Q. Returns (R, pivots)."""
    if not A or not A[0]:
        return [row[:] for row in A], []
    M = [row[:] for row in A]
    rows, cols = len(M), len(M[0])
    pivots = []
    r = 0
    for c in range(cols):
        if r >= rows:
            break
        piv = None
        for i in range(r, rows):
            if M[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        pv = M[r][c]
        M[r] = [x / pv for x in M[r]]
        for i in range(rows):
            if i != r and M[i][c] != 0:
                fac = M[i][c]
                M[i] = [M[i][j] - fac * M[r][j] for j in range(cols)]
        pivots.append(c)
        r += 1
    return M, pivots

def rank(A):
    _, piv = rref(A)
    return len(piv)

def kernel(A):
    """Exact basis of ker(A) (A: m x n), as list of column vectors (len n)."""
    if not A:
        return []
    m, n = len(A), len(A[0])
    if n == 0:
        return []
    R, pivots = rref(A)
    pivset = set(pivots)
    free = [c for c in range(n) if c not in pivset]
    basis = []
    for f in free:
        v = [F(0)] * n
        v[f] = F(1)
        for ri, pc in enumerate(pivots):
            v[pc] = -R[ri][f]
        basis.append(v)
    return basis

def solve(A, b):
    """Solve A x = b over Q; return one solution or None."""
    m, n = len(A), len(A[0])
    M = [A[i][:] + [b[i]] for i in range(m)]
    R, pivots = rref(M)
    pivset = set(pivots)
    # check consistency
    for i in range(m):
        if all(R[i][j] == 0 for j in range(n)) and R[i][n] != 0:
            return None
    x = [F(0)] * n
    for ri, pc in enumerate(pivots):
        if pc < n:
            x[pc] = R[ri][n]
    return x

def ldl_inertia(A):
    """Exact Sylvester/LDL^T inertia of a symmetric matrix over Q.
    Returns (n_pos, n_neg, n_zero). Uses exact fraction Gaussian elimination
    on the symmetric matrix (congruence via simultaneous row/col ops)."""
    n = len(A)
    M = [row[:] for row in A]
    n_pos = n_neg = n_zero = 0
    i = 0
    while i < n:
        # find pivot
        if M[i][i] == 0:
            # try to find a nonzero diagonal by swapping, else a 2x2 block
            swapped = False
            for j in range(i + 1, n):
                if M[j][j] != 0:
                    # swap rows/cols i and j (congruence)
                    M[i], M[j] = M[j], M[i]
                    for r in range(n):
                        M[r][i], M[r][j] = M[r][j], M[r][i]
                    swapped = True
                    break
            if not swapped:
                # look for off-diagonal nonzero M[i][j] to make a 2x2 pivot
                found = False
                for j in range(i + 1, n):
                    if M[i][j] != 0:
                        # add row/col j to i to create nonzero diagonal
                        for r in range(n):
                            M[r][i] += M[r][j]
                        M[i] = [M[i][c] + M[j][c] for c in range(n)]
                        # fix symmetry: recompute column i from row i
                        for r in range(n):
                            M[r][i] = M[i][r]
                        found = True
                        break
                if not found:
                    n_zero += 1
                    i += 1
                    continue
        piv = M[i][i]
        if piv > 0:
            n_pos += 1
        elif piv < 0:
            n_neg += 1
        else:
            n_zero += 1
            i += 1
            continue
        # eliminate
        for r in range(i + 1, n):
            if M[r][i] != 0:
                fac = M[r][i] / piv
                for c in range(i, n):
                    M[r][c] -= fac * M[i][c]
                for c in range(i, n):
                    M[c][r] -= fac * M[c][i]
        i += 1
    return (n_pos, n_neg, n_zero)

def is_psd(A):
    p, n, z = ldl_inertia(A)
    return n == 0

def is_positive_definite(A):
    p, n, z = ldl_inertia(A)
    return n == 0 and z == 0

def charpoly(A):
    """Exact characteristic polynomial det(xI - A) over Q via Faddeev-LeVerrier.
    Returns list of coefficients [c0, c1, ..., cn] with det(xI-A)=sum c_i x^i,
    c_n = 1."""
    n = len(A)
    coeffs = [F(0)] * (n + 1)
    coeffs[n] = F(1)
    B = identity(n)
    for k in range(1, n + 1):
        AB = mat_mul(A, B)
        tr = sum(AB[i][i] for i in range(n))
        c = -tr / F(k)
        coeffs[n - k] = c
        B = mat_add(AB, mat_scale(identity(n), c))
    return coeffs


def poly_div_linear(coeffs, r):
    """Divide polynomial (coeffs, ascending) by (x - r) exactly.
    Returns (quotient_coeffs, remainder)."""
    n = len(coeffs) - 1
    if n < 0:
        return [], coeffs[0] if coeffs else F(0)
    q = [F(0)] * n
    acc = coeffs[n]
    q[n - 1] = acc
    for i in range(n - 1, 0, -1):
        acc = coeffs[i] + acc * r
        q[i - 1] = acc
    rem = coeffs[0] + acc * r
    return q, rem


def poly_div_quadratic(coeffs, Q):
    """Divide polynomial (ascending coeffs) by (x^2 - Q).
    Returns (quotient, remainder_as_[r0,r1] meaning r0 + r1 x)."""
    cs = coeffs[:]
    while len(cs) > 1 and cs[-1] == 0:
        cs.pop()
    n = len(cs) - 1
    if n < 2:
        r = cs + [F(0), F(0)]
        return [], r[:2]
    q = [F(0)] * (n - 1)
    work = cs[:]
    for i in range(n, 1, -1):
        coef = work[i]
        q[i - 2] = coef
        work[i] -= coef
        work[i - 2] += coef * Q
    rem = [work[0], work[1] if len(work) > 1 else F(0)]
    while len(q) > 1 and q[-1] == 0:
        q.pop()
    return q, rem


def poly_trim(cs):
    """Strip high-degree zero coefficients (ascending convention)."""
    cs = cs[:]
    while len(cs) > 1 and cs[-1] == 0:
        cs.pop()
    return cs


def poly_deriv(cs):
    """Derivative of an ascending-coeff polynomial over Q."""
    d = [F(i) * cs[i] for i in range(1, len(cs))]
    return d if d else [F(0)]


def poly_mul(a, b):
    """Exact product of ascending-coeff polynomials over Q."""
    res = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x == 0:
            continue
        for j, y in enumerate(b):
            if y == 0:
                continue
            res[i + j] += x * y
    return poly_trim(res)


def poly_divmod_general(a, b):
    """Exact division over Q (ascending coeffs). Returns (quo, rem)."""
    a = poly_trim(a[:])
    b = poly_trim(b[:])
    if len(b) == 1 and b[0] == 0:
        raise ValueError("poly_divmod_general: division by zero polynomial")
    rem = a[:]
    quo = [F(0)] * max(1, len(a) - len(b) + 1)
    while len(rem) >= len(b) and not (len(rem) == 1 and rem[0] == 0):
        k = len(rem) - len(b)
        factor = rem[-1] / b[-1]
        quo[k] += factor
        for j in range(len(b)):
            rem[k + j] -= factor * b[j]
        rem = poly_trim(rem)
    return poly_trim(quo), poly_trim(rem)


def poly_gcd_monic(a, b):
    """Monic gcd of two ascending-coeff polynomials over Q (Euclidean)."""
    a = poly_trim(a[:])
    b = poly_trim(b[:])
    while not (len(b) == 1 and b[0] == 0):
        _, r = poly_divmod_general(a, b)
        a, b = b, r
    if len(a) == 1 and a[0] == 0:
        return [F(1)]
    ld = a[-1]
    return [c / ld for c in a]


def is_rational_square(f):
    """Is the Fraction f a square in Q? Returns (bool, root_or_None). Exact."""
    from math import isqrt
    if f < 0:
        return False, None
    if f == 0:
        return True, F(0)
    n, d = f.numerator, f.denominator
    rn, rd = isqrt(n), isqrt(d)
    if rn * rn == n and rd * rd == d:
        return True, F(rn, rd)
    return False, None


def quartic_quadratic_factors(cs):
    """Exact factorization of a MONIC quartic (ascending [d,c,b,a,1]) into two
    monic quadratics over Q, via the resolvent cubic
        R(U) = U^3 - b U^2 + (ac - 4d) U - (a^2 d - 4 b d + c^2)
    in U = q + s (sum of the constant terms of the two quadratic factors).
    Returns a list of (f1, f2) ascending-coeff quadratic pairs, [] if none.
    Every returned pair is verified by exact multiplication."""
    cs = poly_trim(cs[:])
    if len(cs) != 5 or cs[4] != 1:
        return []
    d, c, b, a = cs[0], cs[1], cs[2], cs[3]
    R = [-(a * a * d - 4 * b * d + c * c), (a * c - 4 * d), -b, F(1)]  # ascending
    out = []
    for U in rational_roots(R):
        ok_u, u = is_rational_square(a * a - 4 * b + 4 * U)
        ok_v, v = is_rational_square(U * U - 4 * d)
        if not (ok_u and ok_v):
            continue
        for su in (u, -u):
            for sv in (v, -v):
                if su * sv != a * U - 2 * c:
                    continue
                p = (a + su) / 2
                r = (a - su) / 2
                q = (U + sv) / 2
                s = (U - sv) / 2
                f1 = [q, p, F(1)]
                f2 = [s, r, F(1)]
                if poly_mul(f1, f2) == cs:
                    if (f1, f2) not in out and (f2, f1) not in out:
                        out.append((f1, f2))
    return out


def poly_pure(coeffs, Q):
    """Exact purity test for a monic polynomial over Q (ascending coeffs).
    A root alpha is 'pure' iff |alpha|^2 == Q.  Pure irreducible factors are:
      * linear (x - r) with r^2 == Q  (rational real root),
      * quadratic x^2 - t x + n with (n == Q and t^2 - 4n < 0)   [complex pair
        alpha, abar, product n = |alpha|^2 = Q, discriminant < 0], or
      * quadratic x^2 - t x + n with (n == -Q and t == 0)          [real pair
        +/- sqrt(Q), i.e. the factor x^2 - Q].
    REPEATED FACTORS (independent cross-check (repeated factors)): purity of all roots of p equals
    purity of all roots of the squarefree part rad(p) = p / gcd(p, p'), so we
    first reduce to the squarefree part exactly (e.g. (x^2-6x/5+1)^2 at Q=1 is
    now recognized PURE, matching V1's W4 charpoly).  Products of two distinct
    pure quadratics (deg 4) are handled by exact resolvent-cubic factorization.
    Returns (is_pure: bool, reason: str).  FAIL-CLOSED: returns
    (False, 'unproven ...') whenever purity cannot be proven exactly (e.g. an
    irreducible factor of degree >= 3 other than the handled deg-4 case) --
    never silently passes."""
    cs = poly_trim(coeffs[:])
    if len(cs) <= 1:
        return (True, "constant")
    lead = cs[-1]
    cs = [c / lead for c in cs]  # monic
    # --- squarefree reduction (roots unchanged; multiplicities dropped) ---
    while len(cs) > 1:
        g = poly_gcd_monic(cs, poly_deriv(cs))
        if len(g) <= 1:
            break
        quo, rem = poly_divmod_general(cs, g)
        if not (len(rem) == 1 and rem[0] == 0):
            raise ValueError("poly_pure: inexact squarefree division")
        cs = poly_trim(quo)
        ld = cs[-1]
        cs = [c / ld for c in cs]
    # --- main extraction loop (cs is now squarefree) ---
    while len(cs) > 1:
        deg = len(cs) - 1
        if deg == 1:
            r = -cs[0]
            return (r * r == Q, "linear root r^2==Q" if r * r == Q else "linear root r^2!=Q")
        # rational root?
        extracted = False
        for r in rational_roots(cs):
            quo, res = poly_div_linear(cs, r)
            if res == 0:
                if r * r != Q:
                    return (False, "rational root r^2!=Q (r=%s)" % r)
                cs = quo
                ld = cs[-1] if cs else F(1)
                cs = [c / ld for c in cs] if cs else [F(1)]
                extracted = True
                break
        if extracted:
            continue
        # real-pair factor x^2 - Q ?
        quo, res = poly_div_quadratic(cs, Q)
        if all(x == 0 for x in res) and quo:
            cs = quo
            ld = cs[-1] if cs else F(1)
            cs = [c / ld for c in cs] if cs else [F(1)]
            continue
        # degree-2 remainder: read off t,n and apply the exact root-purity test
        if deg == 2:
            n = cs[0]
            t = -cs[1]  # x^2 + cs[1] x + cs[0] = x^2 - t x + n
            if n == Q and t * t - 4 * n < 0:
                return (True, "complex pair pure (n==Q, disc<0)")
            if n == -Q and t == 0:
                return (True, "real pair pure (x^2-Q)")
            return (False, "quadratic not pure (n=%s,t=%s,Q=%s)" % (n, t, Q))
        if deg == 4:
            # exact factorization into monic quadratics over Q (resolvent cubic)
            facs = quartic_quadratic_factors(cs)
            if facs:
                anyBothPure = False
                anyImpure = False
                for f1, f2 in facs:
                    pairPure = True
                    for f in (f1, f2):
                        n = f[0]
                        t = -f[1]
                        if not ((n == Q and t * t - 4 * n < 0) or (n == -Q and t == 0)):
                            pairPure = False
                    if pairPure:
                        anyBothPure = True
                    else:
                        anyImpure = True
                if anyBothPure:
                    return (True, "two pure quadratic factors (resolvent-exact)")
                if anyImpure:
                    return (False, "quadratic factor not pure (resolvent-exact)")
            return (False, "unproven (deg 4 squarefree, no rational root, no exact quadratic factorization)")
        # degree >= 3 (other than handled deg 4), no rational root, not
        # divisible by x^2-Q: fail closed
        return (False, "unproven (deg %d squarefree, no rational root, not x^2-Q divisible)" % deg)
    return (True, "fully factored into pure factors")

def poly_eval(coeffs, x):
    r = F(0)
    for c in reversed(coeffs):
        r = r * x + c
    return r

def rational_roots(coeffs):
    """All distinct rational roots of a polynomial with rational coefficients
    (exact, via rational root theorem after clearing denominators)."""
    from math import gcd
    cs = coeffs[:]
    while len(cs) > 1 and cs[-1] == 0:
        cs.pop()
    # factor out x^t for trailing zero constant terms
    roots = []
    while len(cs) > 1 and cs[0] == 0:
        roots.append(F(0))
        cs = cs[1:]
    if len(cs) <= 1:
        return roots
    dens = [c.denominator for c in cs if c != 0]
    l = 1
    for d in dens:
        l = l * d // gcd(l, d)
    int_coeffs = [int(c * l) for c in cs]
    a0 = int_coeffs[0]
    an = int_coeffs[-1]

    def divisors(x):
        x = abs(x)
        if x == 0:
            return [1]
        ds = []
        i = 1
        while i * i <= x:
            if x % i == 0:
                ds.append(i)
                if i != x // i:
                    ds.append(x // i)
            i += 1
        return ds

    for p in divisors(a0):
        for qq in divisors(an):
            for sgn in (1, -1):
                r = F(sgn * p, qq)
                if r not in roots and poly_eval(cs, r) == 0:
                    roots.append(r)
    return roots

def eigenvalues_rational(A):
    """Return (rational_eigenvalues_with_multiplicity, remainder_poly).
    remainder_poly is the monic leftover factor after dividing out all rational
    roots; if its degree >= 1 the matrix has irrational/complex eigenvalues.
    Exact over Q."""
    cp = charpoly(A)
    # strip to monic
    roots = []
    rem = cp[:]
    while True:
        # strip leading zeros
        while len(rem) > 1 and rem[-1] == 0:
            rem.pop()
        if len(rem) <= 1:
            break
        found = None
        for r in rational_roots(rem):
            q, res = poly_div_linear(rem, r)
            if res == 0:
                found = (r, q)
                break
        if found is None:
            break
        r, q = found
        roots.append(r)
        rem = q
    while len(rem) > 1 and rem[-1] == 0:
        rem.pop()
    return roots, rem

# ----------------------------------------------------------------------------
# Graded commutative Poincare-duality algebra with Lefschetz operator
# ----------------------------------------------------------------------------

class GradedAlgebra:
    """
    A* = sum_{k=0}^{d} A^k over Q, commutative cup, Lefschetz L in A^1,
    Poincare pairing S : A^k x A^{d-k} -> Q.

    Represented by:
      d        : complex dimension (top degree)
      basis    : list of (degree, name); index = position
      deg_of   : list of degrees per basis index
      mult     : dict (i,j) -> dict k->Fraction   (cup product, symmetric)
      L        : dict i -> dict j->Fraction       (Lefschetz, raises degree by 1)
      pair     : dict (i,j) -> Fraction           (Poincare pairing; only
                                                  nonzero when deg i + deg j = d)
      Phi      : dict i -> dict j->Fraction       (optional Frobenius similitude)
      alg_basis: set of basis indices declared 'algebraic' (for axiom D)
    """

    def __init__(self, d, basis, mult, L, pair, Phi=None, alg_basis=None, name=""):
        self.d = d
        self.basis = basis              # list of (deg, name)
        self.n = len(basis)
        self.deg = [b[0] for b in basis]
        self.names = [b[1] for b in basis]
        self.mult = mult                # (i,j)->{k:coeff}
        self.L = L                      # i->{j:coeff}
        self.pair = pair                # (i,j)->Fraction
        self.Phi = Phi                  # i->{j:coeff} or None
        self.alg = set(alg_basis) if alg_basis is not None else set(range(self.n))
        self.name = name
        self._index_by_degree = {}
        for idx, dg in enumerate(self.deg):
            self._index_by_degree.setdefault(dg, []).append(idx)

    def indices_of_degree(self, k):
        return self._index_by_degree.get(k, [])

    def cup(self, i, j):
        """cup product of basis vectors i,j -> dict k->coeff."""
        if (i, j) in self.mult:
            return self.mult[(i, j)]
        if (j, i) in self.mult:
            return self.mult[(j, i)]
        return {}

    def cup_vec(self, u, v):
        """cup of two general vectors (dicts index->coeff) -> dict."""
        out = {}
        for i, ci in u.items():
            if ci == 0:
                continue
            for j, cj in v.items():
                if cj == 0:
                    continue
                for k, ck in self.cup(i, j).items():
                    out[k] = out.get(k, F(0)) + ci * cj * ck
        return {k: c for k, c in out.items() if c != 0}

    def L_vec(self, u):
        """Apply Lefschetz operator to vector u (dict)."""
        out = {}
        for i, ci in u.items():
            if ci == 0:
                continue
            for j, cj in self.L.get(i, {}).items():
                out[j] = out.get(j, F(0)) + ci * cj
        return {k: c for k, c in out.items() if c != 0}

    def L_power_vec(self, u, e):
        v = dict(u)
        for _ in range(e):
            v = self.L_vec(v)
        return v

    def pair_vec(self, u, v):
        """Poincare pairing of two vectors."""
        s = F(0)
        for i, ci in u.items():
            if ci == 0:
                continue
            for j, cj in v.items():
                if cj == 0:
                    continue
                p = self.pair.get((i, j), self.pair.get((j, i), F(0)))
                s += ci * cj * p
        return s

    def top_component(self, u):
        """Extract the coefficient of the top-degree (degree d) part, paired
        with the fundamental class. Returns dict of top-degree indices->coeff."""
        return {i: c for i, c in u.items() if self.deg[i] == self.d and c != 0}

    # ----- axiom checks -----------------------------------------------------

    def check_associativity(self):
        """Verify (a*b)*c = a*(b*c) on all basis triples. Returns (ok, witness)."""
        for i in range(self.n):
            for j in range(self.n):
                ij = self.cup(i, j)
                for k in range(self.n):
                    # (i*j)*k
                    left = {}
                    for m, cm in ij.items():
                        for t, ct in self.cup(m, k).items():
                            left[t] = left.get(t, F(0)) + cm * ct
                    # i*(j*k)
                    jk = self.cup(j, k)
                    right = {}
                    for m, cm in jk.items():
                        for t, ct in self.cup(i, m).items():
                            right[t] = right.get(t, F(0)) + cm * ct
                    if left != right:
                        return False, (i, j, k, left, right)
        return True, None

    def check_commutativity(self):
        for i in range(self.n):
            for j in range(self.n):
                if self.cup(i, j) != self.cup(j, i):
                    return False, (i, j)
        return True, None

    def pairing_matrix(self, k):
        """Matrix of S on A^k x A^{d-k}."""
        I = self.indices_of_degree(k)
        J = self.indices_of_degree(self.d - k)
        M = zero_mat(len(I), len(J))
        for a, i in enumerate(I):
            for b, j in enumerate(J):
                M[a][b] = self.pair.get((i, j), self.pair.get((j, i), F(0)))
        return M, I, J

    def check_poincare_duality(self):
        """S : A^k x A^{d-k} -> Q nondegenerate for all k."""
        for k in range(0, self.d // 2 + 1):
            M, I, J = self.pairing_matrix(k)
            if len(I) != len(J):
                return False, ("dim mismatch", k, len(I), len(J))
            if rank(M) != len(I):
                return False, ("degenerate", k)
        return True, None

    def L_matrix(self, k):
        """Matrix of L : A^k -> A^{k+1}."""
        I = self.indices_of_degree(k)
        J = self.indices_of_degree(k + 1)
        M = zero_mat(len(J), len(I))
        for a, i in enumerate(I):
            for j, cj in self.L.get(i, {}).items():
                if j in J:
                    M[J.index(j)][a] += cj
        return M, I, J

    def L_power_matrix(self, k, e):
        """Matrix of L^e : A^k -> A^{k+e}."""
        I = self.indices_of_degree(k)
        J = self.indices_of_degree(k + e)
        M = zero_mat(len(J), len(I))
        for a, i in enumerate(I):
            v = self.L_power_vec({i: F(1)}, e)
            for j, cj in v.items():
                if j in J:
                    M[J.index(j)][a] += cj
        return M, I, J

    def check_hard_lefschetz(self):
        """(B): L^{d-2k} : A^k -> A^{d-k} iso for k <= d/2."""
        for k in range(0, self.d // 2 + 1):
            e = self.d - 2 * k
            if e < 0:
                continue
            M, I, J = self.L_power_matrix(k, e)
            if len(I) != len(J):
                return False, ("dim mismatch", k, len(I), len(J))
            if e == 0:
                continue  # identity, trivially iso
            if rank(M) != len(I):
                return False, ("not iso", k, e)
        return True, None

    def primitive_basis(self, k):
        """Basis of P^k = ker(L^{d-2k+1} : A^k -> A^{d-k+1}), as vectors over
        the A^k basis indices.  Returns (basis_vectors, I)."""
        e = self.d - 2 * k + 1
        I = self.indices_of_degree(k)
        if len(I) == 0:
            return [], I
        if e <= 0:
            # L^{<=0}: for e==0 ker(id)=0 ; for e<0 (k>d/2) primitive = all
            if e == 0:
                return [], I
            return [[F(1) if a == b else F(0) for a in range(len(I))] for b in range(len(I))], I
        J = self.indices_of_degree(k + e)
        if len(J) == 0:
            # target space is zero => kernel is the whole domain
            return [[F(1) if a == b else F(0) for a in range(len(I))] for b in range(len(I))], I
        M, I2, J2 = self.L_power_matrix(k, e)
        ker = kernel(M)  # vectors over I (domain)
        return ker, I

    def HR_form_matrix(self, k, prim_basis, I):
        """Matrix of Q_k on the primitive subspace (given basis vectors over I).
        Q_k(alpha,beta) = S(alpha*beta*L^{d-2k}).  FAIL-CLOSED: raises if
        d-2k < 0 (Q_k undefined for k > d/2)."""
        e = self.d - 2 * k
        if e < 0:
            raise ValueError("HR_form_matrix: negative L-power (k=%d > d/2=%s)"
                             % (k, F(self.d, 2)))
        m = len(prim_basis)
        M = zero_mat(m, m)
        # precompute L^{d-2k} as a vector operation target: we need
        # S(alpha*beta * L^{d-2k}).  alpha*beta in A^{2k}; times L^{d-2k}
        # lands in A^d (top).  S pairs A^d with A^0.
        for a in range(m):
            va = {I[t]: prim_basis[a][t] for t in range(len(I)) if prim_basis[a][t] != 0}
            for b in range(a, m):
                vb = {I[t]: prim_basis[b][t] for t in range(len(I)) if prim_basis[b][t] != 0}
                prod = self.cup_vec(va, vb)          # in A^{2k}
                prodL = self.L_power_vec(prod, e)    # in A^{2k+e}=A^d (top)
                # pair top with A^0 (the unit).  S(top, unit).
                # find unit index (degree 0)
                unit = self.indices_of_degree(0)
                s = F(0)
                for ti, ci in prodL.items():
                    for ui in unit:
                        s += ci * self.pair.get((ti, ui), self.pair.get((ui, ti), F(0)))
                M[a][b] = s
                M[b][a] = s
        return M

    def check_HR(self, k):
        """(Hdg_k): (-1)^k Q_k positive definite on P^k.  FAIL-CLOSED / explicit.
        Returns (holds, inertia_of_signed_form, dim_P, status) where status is
        'ok', 'vacuous' (dim P^k = 0: mathematically vacuous-true but flagged,
        never silently passed as an ordinary True), or 'undefined:k>d/2'
        (fail-closed False)."""
        if 2 * k > self.d:
            return False, None, 0, "undefined:k>d/2"
        res = self.primitive_basis(k)
        if isinstance(res, tuple):
            prim_basis, I = res
        else:
            prim_basis = res
            I = self.indices_of_degree(k)
        if len(prim_basis) == 0:
            return True, (0, 0, 0), 0, "vacuous"
        M = self.HR_form_matrix(k, prim_basis, I)
        if k % 2 == 1:
            M = mat_scale(M, F(-1))
        inertia = ldl_inertia(M)
        holds = (inertia[1] == 0 and inertia[2] == 0)  # no neg, no zero => pos def
        return holds, inertia, len(prim_basis), "ok"

    def numerical_radical(self):
        """Return the left radicals of all complementary-degree pairings."""
        radical = []
        for k in range(self.d + 1):
            I = [i for i in self.indices_of_degree(k) if i in self.alg]
            J = [j for j in self.indices_of_degree(self.d - k) if j in self.alg]
            if I:
                rows = [[self.pair_vec({i: F(1)}, {j: F(1)}) for i in I] for j in J]
                for v in kernel(rows or [[F(0)] * len(I)]):
                    radical.append((k, I, v))
        return not radical, radical

    def check_D(self):
        """Zero radical on the declared graded algebra, A by default."""
        holds, radical = self.numerical_radical()
        return holds, {"n_radical": len(radical), "radical": radical}

    def frobenius_law(self, q):
        """Check the graded, unital, multiplicative and Lefschetz conditions."""
        one, = self.indices_of_degree(0)
        if self.Phi is None:
            return False, False
        phi = self.Phi

        def image(v):
            return {j: c for j in range(self.n)
                    if (c := sum(a * phi.get(i, {}).get(j, 0) for i, a in v.items()))}

        graded = all(self.deg[i] == self.deg[j] for i, v in phi.items()
                     for j, c in v.items() if c)
        multiplicative = graded and image({one: F(1)}) == {one: F(1)} and all(
            image(self.cup(i, j)) == self.cup_vec(phi.get(i, {}), phi.get(j, {}))
            for i in range(self.n) for j in range(self.n))
        lefschetz = self.L.get(one, {})
        return multiplicative, image(lefschetz) == {j: q * c for j, c in lefschetz.items()}

    def check_W(self, q):
        """Return the verdict and the individual tests for the specified Phi."""
        multiplicative, scales_L = self.frobenius_law(q)
        similitude = self.check_similitude(q ** self.d)[0]
        pure, _, problems = self.check_weil_purity(q, lambda k: 2 * k)
        detail = (multiplicative, scales_L, similitude, pure)
        return q > 0 and all(detail), detail, problems

    def Phi_matrix(self, k):
        """Matrix of Phi restricted to A^k.  FAIL-CLOSED: raises ValueError if
        Phi maps any degree-k basis element partly outside A^k (off-degree
        component) -- grade-preservation is mandatory, never silently dropped."""
        I = self.indices_of_degree(k)
        Iset = set(I)
        M = zero_mat(len(I), len(I))
        for a, i in enumerate(I):
            for j, cj in (self.Phi or {}).get(i, {}).items():
                if cj == 0:
                    continue
                if j not in Iset:
                    raise ValueError(
                        "Phi_matrix: off-degree Phi component (deg %d -> deg %d)"
                        % (self.deg[i], self.deg[j]))
                M[I.index(j)][a] += cj
        return M, I

    def check_similitude(self, q):
        """Verify S(Phi x, Phi y) = q S(x,y) on all basis pairs."""
        if self.Phi is None:
            return False, "no Phi"
        for i in range(self.n):
            for j in range(self.n):
                # S(Phi e_i, Phi e_j)
                Pi = self.Phi.get(i, {})
                Pj = self.Phi.get(j, {})
                s = F(0)
                for a, ca in Pi.items():
                    for b, cb in Pj.items():
                        s += ca * cb * self.pair.get((a, b), self.pair.get((b, a), F(0)))
                rhs = q * self.pair.get((i, j), self.pair.get((j, i), F(0)))
                if s != rhs:
                    return False, (i, j, s, rhs)
        return True, None

    def check_weil_purity(self, q, weight):
        """Spectral test: eigenvalues alpha of Phi on A^k satisfy |alpha|^2 = q^{weight(k)}.
        `weight` is k->int (geometric weight = real degree = 2k in complex-degree
        indexing).  EXACT and FAIL-CLOSED (corrected exact purity test): rational
        roots r need r^2==Q; irreducible monic quadratics x^2-tx+n are pure iff
        (n==Q and t^2-4n<0) or (n==-Q and t==0); anything unproven is flagged,
        never silently passed.  Q = q^{weight(k)}."""
        if self.Phi is None:
            return False, "no Phi", []
        problems = []
        for k in range(0, self.d + 1):
            M, I = self.Phi_matrix(k)  # fail-closed on off-degree Phi
            if len(I) == 0:
                continue
            Q = q ** weight(k)
            cp = charpoly(M)
            ok, reason = poly_pure(cp, Q)
            if not ok:
                problems.append((k, reason, "Q=%s" % Q))
        return (len(problems) == 0), None, problems

    def lefshetz_inverse_in_correspondence(self):
        """Return the enriched correspondence verdict and diagnostics."""
        return self.check_C()

    # ----- sl2 Lefschetz inverse Lambda and axiom (C) -----------------------

    def compute_lambda(self):
        """Compute the sl2 lowering operator Lambda : A^k -> A^{k-1} by solving
        [Lambda, L] = H on each A^k, where H = (d-2k)*id on A^k, with
        Lambda|A^0 = 0 and Lambda lowering degree by exactly 1.
        Returns dict i -> {j: coeff} (Lambda(e_i) = sum_j coeff e_j), or None
        if no unique solution."""
        # unknowns: Lambda[i][j] for i in A^k, j in A^{k-1}
        # equations: for each k, each basis vector e_a in A^k:
        #   (L Lambda - Lambda L)(e_a) = (2k-d) e_a
        # L Lambda (e_a) = L( sum_j Lam[a][j] e_j )   [j in A^{k-1}, L:e_j->A^k]
        # Lambda L (e_a) = Lambda( L(e_a) )            [L(e_a) in A^{k+1}]
        # Build linear system over all unknowns.
        unknowns = []  # (i, j) meaning Lambda(e_i) has coeff of e_j
        uindex = {}
        for i in range(self.n):
            k = self.deg[i]
            if k == 0:
                continue
            for j in self.indices_of_degree(k - 1):
                uindex[(i, j)] = len(unknowns)
                unknowns.append((i, j))
        if not unknowns:
            return {}
        rows = []
        rhs = []
        for a in range(self.n):
            k = self.deg[a]
            target_coeff = F(2 * k - self.d)
            # equation: (L Lambda - Lambda L)(e_a) - (d-2k) e_a = 0
            # component-wise over basis vectors b in A^k
            for b in self.indices_of_degree(k):
                row = [F(0)] * len(unknowns)
                # L Lambda (e_a): sum_j Lam[a][j] * L(e_j); L(e_j) in A^k
                for j in self.indices_of_degree(k - 1):
                    if (a, j) in uindex:
                        for c, cc in self.L.get(j, {}).items():
                            if c == b:
                                row[uindex[(a, j)]] += cc
                # Lambda L (e_a): L(e_a) = sum_c Lcoeff e_c (c in A^{k+1});
                #   Lambda(e_c) = sum_j Lam[c][j] e_j (j in A^k)
                for c, cc in self.L.get(a, {}).items():
                    if self.deg[c] == k + 1:
                        for j in self.indices_of_degree(k):
                            if (c, j) in uindex and j == b:
                                row[uindex[(c, j)]] -= cc
                # -(d-2k) e_a component at b
                const = -target_coeff if b == a else F(0)
                rows.append(row)
                rhs.append(-const)
        # solve rows * x = rhs
        sol = solve(rectangular(rows, len(unknowns)), rhs)
        if sol is None:
            return None
        Lambda = {}
        for (i, j), ui in uindex.items():
            if sol[ui] != 0:
                Lambda.setdefault(i, {})[j] = sol[ui]
        return Lambda

    def lambda_matrix(self, Lambda, k):
        """Matrix of Lambda : A^k -> A^{k-1}."""
        I = self.indices_of_degree(k)
        J = self.indices_of_degree(k - 1)
        M = zero_mat(len(J), len(I))
        for a, i in enumerate(I):
            for j, cj in (Lambda or {}).get(i, {}).items():
                if j in J:
                    M[J.index(j)][a] += cj
        return M, I, J

    def check_C(self):
        """(C): the sl2 Lefschetz inverse Lambda is an algebraic correspondence.

        LAB MODELING (documented): every generator built from cup products,
        L, the S-adjoint L^dagger = S^{-1}L^T S, and degree projections Pi_k is
        degree-NON-DECREASING on each graded block (L and L^dagger both raise
        degree by 1; cup(a) raises by deg(a) >= 0; Pi_k preserves).  Lambda
        LOWERS degree by 1.  Hence Lambda is never a polynomial in
        {cup(a), L, L^dagger, Pi_k} -- verified exactly below.  This is the
        lab shadow of Standard Conjecture C being genuinely about algebraicity
        beyond cup data (cf. companion study A Thm 5(a): class-cup != correspondence
        composition).  We therefore record two values:
          pure  : Lambda in <cup(a), L, L^dagger, Pi_k>   (expected False)
          enriched : Lambda in that algebra ADJOINED with the degree-lowering
                     rank-1 Künneth correspondences R_{ij}(x)=S(x,e_j)e_i,
                     deg(e_i)-deg(e_j) = -1 (declared algebraic: transpose /
                     off-diagonal cycles).  These span all degree-lowering
                     operators, so enriched = True whenever Lambda exists.
        Returns (enriched_holds, detail_dict)."""
        Lambda = self.compute_lambda()
        if Lambda is None:
            return False, {"error": "no unique sl2 Lambda"}
        N = self.n
        # verify Lambda is degree-lowering by exactly 1
        lowering = all(self.deg[j] == self.deg[i] - 1
                       for i in range(N) for j in (Lambda.get(i) or {}))
        # pure-lab membership test (finite spanning set of words)
        Sfull = zero_mat(N, N)
        for i in range(N):
            for j in range(N):
                Sfull[i][j] = self.pair.get((i, j), self.pair.get((j, i), F(0)))

        def op_L():
            M = zero_mat(N, N)
            for i in range(N):
                for j, cj in self.L.get(i, {}).items():
                    M[j][i] += cj
            return M
        Lm = op_L()
        Rt = mat_mul(transpose(Lm), Sfull)
        Ld = zero_mat(N, N)
        ld_ok = True
        for c in range(N):
            sol = solve(Sfull, [Rt[r][c] for r in range(N)])
            if sol is None:
                ld_ok = False
                break
            for r in range(N):
                Ld[r][c] = sol[r]

        def op_proj(k):
            M = zero_mat(N, N)
            for i in self.indices_of_degree(k):
                M[i][i] = F(1)
            return M
        LamM = zero_mat(N, N)
        for i in range(N):
            for j, cj in (Lambda or {}).get(i, {}).items():
                LamM[j][i] += cj
        span_ops = []
        if ld_ok:
            for i in range(self.d + 1):
                Li = mat_pow(Lm, i)
                for j in range(self.d + 1):
                    base = mat_mul(Li, mat_pow(Ld, j))
                    for k in range(self.d + 1):
                        span_ops.append(mat_mul(base, op_proj(k)))
        pure = in_span(LamM, span_ops) if span_ops else False
        # enriched: adjoin degree-lowering rank-1 Künneth correspondences
        # R_{ij}(x) = S(x,e_j) e_i  maps A^{d-deg(j)} -> A^{deg(i)}; it lowers
        # degree by exactly 1 iff deg(i)+deg(j) = d-1.  As (i,j) range over
        # such pairs these span ALL degree-(−1) operators (PD makes S(.,e_j)
        # span the dual), so Lambda (degree −1) lies in their span.
        rank1 = []
        for i in range(N):
            for j in range(N):
                if self.deg[i] + self.deg[j] == self.d - 1:
                    R = zero_mat(N, N)
                    for x in range(N):
                        s = self.pair.get((x, j), self.pair.get((j, x), F(0)))
                        if s != 0:
                            R[i][x] = s
                    rank1.append(R)
        enriched = in_span(LamM, span_ops + rank1) if (span_ops or rank1) else False
        return enriched, {"lowering": lowering, "pure": pure,
                          "enriched": enriched, "ld_ok": ld_ok,
                          "n_rank1": len(rank1)}

    def summary(self):
        return {
            "name": self.name,
            "d": self.d,
            "dims": {k: len(self.indices_of_degree(k)) for k in range(0, self.d + 1)},
        }
