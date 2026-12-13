"""Exact quadratic Hamiltonian steps and energy replays, with unit kinetic mass."""

from fractions import Fraction as Q
from math import gcd, lcm

from .matrix import (J, _q, add, bareiss, eye, inverse, matrix, mul, scale,
                     symplectic, transpose)
from .spectrum import ldl

EULER, VERLET, MIDPOINT, RATIONAL_FOURTH = range(4)


def blocks(a, b, c, d):
    """Join four equally sized square blocks."""
    return matrix([x + y for x, y in zip(a, b)] + [x + y for x, y in zip(c, d)])


def _verlet(k, h):
    i = eye(len(k))
    a = add(i, scale(-h*h/2, k))
    effective = mul(k, add(i, scale(-h*h/4, k)))
    return blocks(a, scale(h, i), scale(-h, effective), a), effective


def step(method, k, h):
    """Return (map, quadratic form, positive invariant flag) after exact checks.

    For Euler the form is the physical energy used to measure growth.
    For the other methods it is an invariant, possibly indefinite.
    """
    k, h = matrix(k), _q(h)
    ldl(k)
    if h <= 0 or type(method) is not int or method not in range(4):
        raise ValueError("invalid step or method")
    n = len(k)
    i, z = eye(n), scale(0, k)
    d = blocks(k, z, z, i)
    if method == EULER:
        t = blocks(i, scale(h, i), scale(-h, k), i)
        jac = bareiss(t)
        if jac <= 1 or jac != bareiss(add(i, scale(h*h, k))) or symplectic(t):
            raise ArithmeticError("Euler volume factor")
        growth = scale(h*h, blocks(mul(k, k), z, z, k))
        ldl(growth)
        if mul(transpose(t), mul(d, t)) != add(d, growth):
            raise ArithmeticError("Euler energy increment")
        return t, d, False
    if method == VERLET:
        t, effective = _verlet(k, h)
        d = blocks(effective, z, z, i)
    elif method == MIDPOINT:
        # Solve for the average momentum using an n-dimensional Schur complement.
        u = inverse(add(i, scale(h*h/4, k)))
        a = add(scale(2, u), scale(-1, i))
        t = blocks(a, scale(h, u), scale(-h, mul(k, u)), a)
        b = scale(h/2, mul(J(n), d))
        if mul(add(eye(2*n), scale(-1, b)), t) != add(eye(2*n), b):
            raise ArithmeticError("midpoint equation")
    else:
        weights = tuple(Q(x, 6) for x in (1, 1, 1, 1, -2, 1, 1, 1, 1))
        if sum(weights) != 1 or sum(w**3 for w in weights) or weights != weights[::-1]:
            raise ArithmeticError("fourth-order conditions")
        t = eye(2*n)
        for w in weights:
            t = mul(t, _verlet(k, w*h)[0])
        c = tuple(row[:n] for row in t[n:])
        b = tuple(row[n:] for row in t[:n])
        d = blocks(scale(-1/h, c), z, z, scale(1/h, b))
    if not symplectic(t) or d != transpose(d) or mul(transpose(t), mul(d, t)) != d:
        raise ArithmeticError("step or quadratic invariant")
    try:
        ldl(d)
        positive = True
    except ValueError:
        positive = False
    if n == 1:
        x, tr = h*h*k[0][0], t[0][0] + t[1][1]
        if method == VERLET and (tr != 2-x or (abs(tr) < 2) != (x < 4) or positive != (x < 4)):
            raise ArithmeticError("Verlet boundary")
        if method == MIDPOINT and (tr != 2*(4-x)/(4+x) or abs(tr) >= 2 or not positive):
            raise ArithmeticError("midpoint stability")
    return t, d, positive


def _clear(xs):
    den = lcm(*(x.denominator for x in xs))
    return tuple(x.numerator * (den // x.denominator) for x in xs), den


def replay(method, t, d, z, steps):
    """Advance every step, comparing exact energies by integer cross products.

    Vectors use a common denominator, cancelled as soon as possible.
    The limit prevents unbounded growth on untrusted orbit requests.
    """
    if type(method) is not int or method not in range(4):
        raise ValueError("unknown integrator")
    t, d = matrix(t), matrix(d)
    n = len(t)
    z = tuple(map(_q, z))
    if len(z) != n or not any(z) or type(steps) is not int or not 1 <= steps <= 100000:
        raise ValueError("invalid orbit")
    if len(d) != n or any(len(row) != n for row in t + d):
        raise ValueError("orbit dimensions")
    a, den = _clear(sum(t, ()))
    g, gd = _clear(sum(d, ()))
    rows = [tuple((j, v) for j, v in enumerate(a[i:i+n]) if v) for i in range(0, n*n, n)]
    terms = [(k//n, k % n, v) for k, v in enumerate(g) if v]

    def energy_num(x):
        return sum(v*x[i]*x[j] for i, j, v in terms)

    x, den_x = _clear(z)
    e, factor = energy_num(x), den_x**2
    initial = Q(e, 2*gd*factor)
    jac = bareiss(t)
    for _ in range(steps):
        y = tuple(sum(v*x[j] for j, v in row) for row in rows)
        den_x *= den
        cancel = gcd(den_x, *y)
        if cancel != 1:
            den_x //= cancel
            y = tuple(v//cancel for v in y)
        if den_x.bit_length() > 4096 or any(v.bit_length() > 4096 for v in y):
            raise OverflowError("orbit exceeds 4096 bits")
        new_e, new_factor = energy_num(y), den_x**2
        after, before = new_e*factor, e*new_factor
        if method == EULER:
            if after <= before or (n == 2 and after*jac.denominator != before*jac.numerator):
                raise ArithmeticError("Euler growth")
        elif after != before:
            raise ArithmeticError("shadow drift")
        x, e, factor = y, new_e, new_factor
    return tuple(Q(v, den_x) for v in x), initial, Q(e, 2*gd*factor)


def yoshida(h, modes=1):
    """Three-stage Yoshida via the regular representation.

    Multiplication by c, where c^3=2, acts on the basis (1,c,c^2) by C.
    A 2m x 2m field matrix acts on 6m rational coordinates. We transpose
    the array of 3 x 3 blocks without transposing the blocks themselves.
    The two cases have stiffness [1] and [[2,1],[1,2]] respectively.
    """
    h = _q(h)
    if h <= 0 or type(modes) is not int or modes not in (1, 2):
        raise ValueError("Yoshida step or mode count")
    c = matrix(((0, 0, 2), (1, 0, 0), (0, 1, 0)))
    i, z = eye(3), scale(0, c)
    a = inverse(add(scale(2, i), scale(-1, c)))
    b = add(i, scale(-2, a))
    cube = lambda m: mul(m, mul(m, m))
    if add(scale(2, cube(a)), cube(b)) != z:
        raise ArithmeticError("Yoshida order")
    n = 3*modes
    unit, zero = eye(n), scale(0, eye(n))
    t = eye(2*n)
    for w in (a, b, a):
        wk = w if modes == 1 else blocks(scale(2, w), w, w, scale(2, w))
        wi = w if modes == 1 else blocks(w, z, z, w)
        kick = blocks(unit, zero, scale(-h/2, wk), unit)
        drift = blocks(unit, scale(h, wi), zero, unit)
        t = mul(mul(kick, mul(drift, kick)), t)

    r, s, u, v = (tuple(row[j:j+n] for row in t[k:k+n])
                  for k in (0, n) for j in (0, n))
    # The four blocks are commuting polynomials in K over the cubic field.
    if add(mul(r, v), scale(-1, mul(s, u))) != unit or bareiss(t) != 1:
        raise ArithmeticError("Yoshida determinant")
    adjoint = matrix(tuple(t[3*(j//3)+i%3][3*(i//3)+j%3] for j in range(2*n))
                     for i in range(2*n))
    d = blocks(scale(-1/h, u), zero, zero, scale(1/h, s))
    for f in (J(n), d):
        if mul(adjoint, mul(f, t)) != f:
            raise ArithmeticError("Yoshida invariant")
    return tuple(tuple(tuple(m[row+k][col] for k in range(3))
                       for row in range(0, 2*n, 3) for col in range(0, 2*n, 3))
                 for m in (t, d))
