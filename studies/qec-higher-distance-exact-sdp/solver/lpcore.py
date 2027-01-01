"""Solver-side LP machinery (floats allowed here; certificates are re-verified exactly elsewhere)."""
from fractions import Fraction as Fr
from math import comb
import numpy as np
from scipy.optimize import linprog

def kraw(j, i, n, Q):
    """Krawtchouk K_j(i; n, Q) = sum_s (-1)^s (Q-1)^{j-s} C(i,s) C(n-i,j-s)."""
    return sum((-1)**s * (Q-1)**(j-s) * comb(i, s) * comb(n-i, j-s) for s in range(j+1))

def shadow_coef(j, i, n, q):
    """R_j(i;n,q) = [y^j x^{n-j}] ((q-1)x+(q+1)y)^{n-i} (y-x)^i  (j = # symmetric sites)."""
    tot = 0
    for s in range(max(0, i+j-n), min(i, j)+1):  # s = # support sites carrying y (Sym)
        tot += comb(i, s) * (-1)**(i-s) * comb(n-i, j-s) * (q+1)**(j-s) * (q-1)**(n-i-j+s)
    return tot

def constraints(n, K, d, q, pure=False, extra=()):
    """Rows over variables a=(A_1..A_n) (A_0=1 fixed).
    returns list of (kind, name, coeffs[0..n] incl. A_0 coefficient, ) meaning
      kind 'eq': sum_i c_i A_i == 0 ;  kind 'ge': sum_i c_i A_i >= 0
    All coefficients are exact Fractions / ints, scaled to integers where convenient."""
    rows = []
    N = q**n
    # B_j - A_j with B_j = (K/N) sum_i K_j(i) A_i ; scale by N
    for j in range(n+1):
        c = [K*kraw(j, i, n, q*q) - (N if i == j else 0) for i in range(n+1)]
        if j < d:
            rows.append(('eq', f'KL{j}', c))
        else:
            rows.append(('ge', f'BA{j}', c))
    for j in range(n+1):
        rows.append(('ge', f'SH{j}', [shadow_coef(j, i, n, q) for i in range(n+1)]))
    if pure:
        for j in range(1, d):
            c = [0]*(n+1); c[j] = 1
            rows.append(('eq', f'PU{j}', c))
    if 'Bcap' in extra:   # B_j <= C(n,j)(q^2-1)^j  :  C(n,j)(q^2-1)^j*N - K sum K_j(i)A_i >= 0 (scaled)
        for j in range(1, n+1):
            c = [-K*kraw(j, i, n, q*q) for i in range(n+1)]
            c[0] += comb(n, j)*(q*q-1)**j*N
            rows.append(('ge', f'BC{j}', c))
    return rows

def lp_feasible(n, K, d, q, pure=False, extra=()):
    rows = constraints(n, K, d, q, pure, extra)
    Aeq, beq, Aub, bub = [], [], [], []
    for kind, name, c in rows:
        lhs = [float(x) for x in c[1:]]; rhs = -float(c[0])
        if kind == 'eq':
            Aeq.append(lhs); beq.append(rhs)
        else:
            Aub.append([-x for x in lhs]); bub.append(-rhs)
    # scale rows
    def sc(A, b):
        A = np.array(A); b = np.array(b)
        s = np.maximum(np.abs(A).max(axis=1), np.abs(b)); s[s == 0] = 1
        return A/s[:, None], b/s
    Aeq, beq = sc(Aeq, beq); Aub, bub = sc(Aub, bub)
    r = linprog(np.zeros(n), A_ub=Aub, b_ub=bub, A_eq=Aeq, b_eq=beq, bounds=[(0, None)]*n, method='highs')
    return r.status == 0, r

def farkas(n, K, d, q, pure=False, extra=()):
    """Find exact Farkas certificate: multipliers y (eq, free), z (ge, >=0) with
    total coefficient on A_i (i>=1) <= 0 and constant term (coef of A_0) < 0.
    (Since sum (y*eq + z*ge) >= 0 for any feasible A, but it's = const + sum c_i A_i <= const < 0.)"""
    rows = constraints(n, K, d, q, pure, extra)
    m = len(rows)
    norms = [max(abs(x) for x in c) or 1 for _, _, c in rows]
    M = np.array([[float(x)/norms[r] for x in rows[r][2]] for r in range(m)])  # m x (n+1)
    # variables w_r (scaled multipliers); eq rows free, ge rows >= 0
    # constraints: sum_r w_r M[r,i] <= 0 for i>=1 ; sum_r w_r M[r,0] = -1
    A_ub = M[:, 1:].T
    b_ub = np.zeros(n)
    A_eq = M[:, :1].T
    b_eq = np.array([-1.0])
    bounds = [(None, None) if rows[r][0] == 'eq' else (0, None) for r in range(m)]
    # minimize L1-ish: prefer sparse -> minimize sum of ge multipliers (+ tiny)
    cost = np.array([0.0 if rows[r][0] == 'eq' else 1.0 for r in range(m)])
    res = linprog(cost, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method='highs')
    if res.status != 0:
        return None
    w = res.x
    # exact repair via active set
    return exact_from_float(rows, norms, w, n)

def exact_from_float(rows, norms, w, n, tol=1e-9):
    m = len(rows)
    import sympy
    active = [r for r in range(m) if rows[r][0] == 'eq' or w[r] > tol]
    M = [[Fr(rows[r][2][i]) for i in range(n+1)] for r in range(m)]
    colval = [sum(w[r]*float(M[r][i])/norms[r] for r in range(m)) for i in range(n+1)]
    tight = [i for i in range(1, n+1) if colval[i] > -1e-7]
    # unknowns: u_r for r in active (true multipliers = u_r)
    # equations: sum_r u_r M[r][i] = 0 for i in tight ; sum_r u_r M[r][0] = -1
    eqs = [[M[r][i] for r in active] for i in tight] + [[M[r][0] for r in active]]
    rhs = [Fr(0)]*len(tight) + [Fr(-1)]
    A = sympy.Matrix(eqs); b = sympy.Matrix(rhs)
    # particular solution near float: solve least squares exactly via sympy gauss_jordan with params
    sol, params = A.gauss_jordan_solve(b)
    if params.shape[0] > 0:
        # set free params from float values
        subs = {}
        guess = {active[k]: w[active[k]]/norms[active[k]] for k in range(len(active))}
        # choose params = rational approx of float values of corresponding variables
        # find which variables are free: those whose sol entry equals the param symbol
        for k in range(len(active)):
            e = sol[k]
            if e.is_Symbol and e in params:
                subs[e] = sympy.Rational(Fr(guess[active[k]]).limit_denominator(10**6).numerator,
                                         Fr(guess[active[k]]).limit_denominator(10**6).denominator)
        for p in params:
            subs.setdefault(p, 0)
        sol = sol.subs(subs)
    u = [Fr(0)]*m
    for k, r in enumerate(active):
        v = sympy.Rational(sol[k])
        u[r] = Fr(int(v.p), int(v.q))
    return u

def check_cert(rows, u, n):
    tot = [sum(u[r]*rows[r][2][i] for r in range(len(rows))) for i in range(n+1)]
    ok = all(u[r] >= 0 for r in range(len(rows)) if rows[r][0] == 'ge')
    ok = ok and all(t <= 0 for t in tot[1:]) and tot[0] < 0
    return ok, tot

def lp_kmax(n, d, q, pure=False, extra=(), Kmax=None):
    Kmax = Kmax or q**(n-2*(d-1)) + 1 if n-2*(d-1) >= 0 else 2
    best = None
    for K in range(1, Kmax+1):
        f, _ = lp_feasible(n, K, d, q, pure, extra)
        if not f:
            return K-1
    return Kmax
