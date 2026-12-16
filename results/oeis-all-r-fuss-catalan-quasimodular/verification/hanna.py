"""Direct solution of Hanna's bilateral equation

    x * y * A(x, y)^r  =  sum_{m in Z} (-1)^m x^(m(m+1)/2) A(x, y)^m

in Q[[x, y]] (truncated), for arbitrary rational r, using nothing but the equation itself:
no Jacobi triple product, no Eisenstein series, no Lagrange inversion.

Writing A = 1 + B, the right-hand side is sum_{j>=0} theta_j(x) B^j with
theta_j(x) = sum_{m in Z} (-1)^m x^(m(m+1)/2) C(m, j).  One has theta_0 = 0 and theta_1(0) = 1,
so B is the unique fixed point of  B = (x y (1+B)^r - sum_{j>=2} theta_j B^j) / theta_1,
and each pass of the iteration below fixes one more order in y.
"""
from fractions import Fraction as Fr


def gbinom(m, j):
    """Generalised binomial C(m, j) for rational m."""
    v = Fr(1)
    for i in range(j):
        v = v * (Fr(m) - i) / (i + 1)
    return v


class Biv:
    """Truncated bivariate series: c[k][n] = coefficient of y^k x^n, k<=K, n<=N."""

    def __init__(self, K, N, c=None):
        self.K, self.N = K, N
        self.c = c if c is not None else [[Fr(0)] * (N + 1) for _ in range(K + 1)]

    def __add__(self, o):
        return Biv(self.K, self.N, [[a + b for a, b in zip(r, s)] for r, s in zip(self.c, o.c)])

    def scale(self, t):
        return Biv(self.K, self.N, [[t * a for a in r] for r in self.c])

    def __mul__(self, o):
        K, N = self.K, self.N
        out = [[Fr(0)] * (N + 1) for _ in range(K + 1)]
        for k1 in range(K + 1):
            r1 = self.c[k1]
            nz1 = [(i, a) for i, a in enumerate(r1) if a]
            if not nz1:
                continue
            for k2 in range(K + 1 - k1):
                r2 = o.c[k2]
                nz2 = [(j, b) for j, b in enumerate(r2) if b]
                if not nz2:
                    continue
                tgt = out[k1 + k2]
                for i, a in nz1:
                    for j, b in nz2:
                        if i + j > N:
                            break
                        tgt[i + j] += a * b
        return Biv(K, N, out)

    def mul_x_series(self, s):
        """Multiply by a univariate series in x (list of length N+1)."""
        K, N = self.K, self.N
        out = [[Fr(0)] * (N + 1) for _ in range(K + 1)]
        for k in range(K + 1):
            for i, a in enumerate(self.c[k]):
                if not a:
                    continue
                for j in range(N + 1 - i):
                    if s[j]:
                        out[k][i + j] += a * s[j]
        return Biv(K, N, out)


def xs_inv(s, N):
    inv = [Fr(0)] * (N + 1)
    inv[0] = 1 / Fr(s[0])
    for n in range(1, N + 1):
        inv[n] = -inv[0] * sum(s[i] * inv[n - i] for i in range(1, n + 1))
    return inv


def theta_coeffs(jmax, N):
    """theta_j(x) = sum_{m in Z} (-1)^m x^(m(m+1)/2) C(m, j)  (so Theta(1+B) = sum_j theta_j B^j)."""
    out = [[Fr(0)] * (N + 1) for _ in range(jmax + 1)]
    m = 0
    while m * (m + 1) // 2 <= N:
        e = m * (m + 1) // 2
        for mm in (m, -1 - m):  # both have triangular exponent e
            sgn = -1 if mm % 2 else 1
            for j in range(jmax + 1):
                out[j][e] += sgn * gbinom(mm, j)
        m += 1
    return out


def solve_hanna(r, K, N):
    """Return B = A - 1 as a Biv with y-degree <= K, x-degree <= N."""
    th = theta_coeffs(K, N)
    if not all(v == 0 for v in th[0]):  # theta_0 = 0
        raise RuntimeError("theta_0 failed to vanish identically")
    inv1 = xs_inv(th[1], N)  # theta_1 = (x;x)^3 by Jacobi
    B = Biv(K, N)
    xy = Biv(K, N)
    xy.c[1][1] = Fr(1)
    for _ in range(K):  # each pass gains one order in y
        pw = [None, B]
        for j in range(2, K + 1):
            pw.append(pw[-1] * B)
        rhs = Biv(K, N)
        rhs.c[0][0] = Fr(1)  # (1+B)^r
        for j in range(1, K + 1):
            g = gbinom(r, j)
            if g:
                rhs = rhs + pw[j].scale(g)
        rhs = xy * rhs
        for j in range(2, K + 1):
            rhs = rhs + pw[j].mul_x_series([-v for v in th[j]])
        B = rhs.mul_x_series(inv1)
    return B, th
