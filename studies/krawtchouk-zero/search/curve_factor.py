"""Exact fixed-offset curves for MO 515696. Run with python3 -I -B.

Default: factors, genus certificates and family checks. Optional:
  --gp /path/to/gp   certify the m=7 classification with PARI thueinit(...,1)
  --a-max N         for m=9..20 check 9 <= A <= N and every k >= A
  --m-max N         for A=8 check 9 <= m <= N and every k >= 8
"""
import argparse
import ast
from math import comb, factorial, gcd, isqrt
import subprocess

import sympy as sp

A, B, N, M, V, K = sp.symbols("A B N m V k")
PRIMES = (13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73)
SCAN_MODULI = (8, 9, 5, 7, 11, *PRIMES)


def require(condition):
    if not condition:
        raise RuntimeError("Exact check failed")


def coeff(a, b, k):
    """Direct alternating binomial sum."""
    return sum((-1)**j * comb(a, j) * comb(b, k-j)
               for j in range(max(0, k-b), min(a, k)+1))


def fixed_offset(m, p):
    """2^q times the falling-factorial polynomial for A modulo 2 equal to p."""
    if m < p:
        return sp.S.Zero
    q, r = divmod(m-p, 2)
    return sp.expand(sum(
        (-1)**j * comb(m, p+2*j)
        * sp.prod(A-p-2*i for i in range(j))
        * sp.prod(B-r-2*i for i in range(q-j))
        for j in range(q+1)
    ))


def smooth_prime(f, x, y):
    """A good prime where both the affine curve and its infinity divisor are smooth."""
    polynomial = sp.Poly(f, x, y)
    degree = polynomial.total_degree()
    leading = sum(c*x**i*y**j for (i, j), c in polynomial.terms() if i+j == degree)
    for prime in (11, *PRIMES):
        chart = sp.Poly(leading.subs(y, 1), x, modulus=prime)
        if chart.degree() != degree or sp.gcd(chart, chart.diff()).degree() != 0:
            continue
        basis = sp.groebner([f, sp.diff(f, x), sp.diff(f, y)], x, y,
                            modulus=prime, order="grevlex")
        if list(basis) == [1]:
            return prime
    raise ArithmeticError(f"No smooth reduction found for {f}")


def quartic_quotient(f):
    """Discriminant of the quotient by centered coordinate negation."""
    x, y = sp.symbols("x y")
    centered = sp.Poly(16*f.subs({A: (x-1)/2, B: (y-1)/2}), x, y)
    require(all((i+j) % 2 == 0 for (i, j), _ in centered.terms()))
    h0, h2, h4 = [
        sum(c*y**j for (i, j), c in centered.terms() if i+j == e)
        for e in (0, 2, 4)
    ]
    discriminant = sp.Poly(h2*h2-4*h0*h4, y)
    require(discriminant.degree() == 4 and discriminant.discriminant() != 0)
    return discriminant.as_expr()


def curve_table():
    for m in range(21):
        for p in (0, 1):
            f = fixed_offset(m, p)
            unit, factors = sp.factor_list(f, A, B)
            print(f"m={m:2}, p={p}, unit={unit}")
            for factor, power in factors:
                require(power == 1)
                degree = sp.Poly(factor, A, B).total_degree()
                prime = smooth_prime(factor, A, B)
                genus = (degree-1)*(degree-2)//2
                print(f"  d={degree}, g={genus}, prime={prime}, exp={power}: {factor}")
                if degree == 4:
                    print(f"  Genus-one quotient y^2 = {quartic_quotient(factor)} (variable y on right denotes slope)")


def degree_eight():
    prev, q = sp.S.One, M
    for j in range(1, 8):
        prev, q = q, sp.expand(M*q - j*(N-j+1)*prev)
    quotient = sp.Poly(q, M).as_dict()
    require(all(e % 2 == 0 for e, in quotient))
    quartic = sum(c*V**(e//2) for (e,), c in quotient.items())
    prime = smooth_prime(quartic, N, V)
    require(sp.expand(quartic.subs(V, 0)-105*N*(N-2)*(N-4)*(N-6)) == 0)
    # V=0 misses infinity, so V has four distinct simple poles there.
    require(sp.Poly(quartic, N, V).coeff_monomial(N**4) == 105)
    in_k = sp.Poly(quartic.subs({N: 2*K+M, V: M**2}), M, K)
    from_binomials = factorial(8)*sum(
        (-1)**i * sp.prod(K-j for j in range(i)) * sp.prod(M-j for j in range(8-2*i))
        / (factorial(i)*factorial(8-2*i))
        for i in range(5)
    )
    require(in_k == sp.Poly(from_binomials, M, K))
    unit, factors = sp.factor_list(in_k.as_expr(), M, K)
    require(len(factors) == 1 and factors[0][1] == 1)
    print(f"A=8: quotient genus 3 (prime {prime}); double cover genus 9; unit {unit}")
    print(f"  8! R = {quartic} with N=2k+m and V=m^2")
    return in_k.as_expr()


def families():
    s, d = A+B, B-A
    for conic, t, u in (
        ((s+1)**2-2*d*d-1, 6, 2),
        (3*(s+1)**2-4*d*d-11, 14, 6),
        ((s+1)**2-2*d*d-17, 6, 2),
    ):
        require(sp.expand(conic.subs({A: B, B: t*B+u-A}, simultaneous=True)-conic) == 0)
    conic = 5*A*A-10*A*B+B*B-4*B+3
    next_odd = 10*A+4-B
    require(sp.expand(conic.subs({A: 2*next_odd-A, B: next_odd},
                                 simultaneous=True)-conic) == 0)
    for m, seed, multiplier, shift, expected in (
        (4, (14, 84), 6, 2, (84, 492, 286)),
        (6, (34, 480), 14, 6, (480, 6692, 3583)),
        (6, (62, 870), 14, 6, (870, 12124, 6494)),
        (8, (19, 113), 6, 2, (113, 661, 383)),
        (8, (31, 183), 6, 2, (183, 1069, 622)),
    ):
        a, b = seed
        c = multiplier*b+shift-a
        triple = (b, c, (b+c-m)//2)
        require(coeff(a, b, (a+b-m)//2) == 0 and triple == expected and coeff(*triple) == 0)
        print(f"m={m}: {seed} -> {triple}")
    for odd, even, expected in ((23, 44, 421), (61, 116, 1103)):
        next_odd = 10*even+4-odd
        triple = (even, next_odd, (even+next_odd-5)//2)
        require(next_odd == expected and coeff(odd, even, (odd+even-5)//2) == 0)
        require(coeff(*triple) == 0)
        print(f"m=5: {(odd, even)} -> {triple}")


def seven(gp):
    """Solve the finite Thue set and recover all signed integer (A,B)."""
    x, y = sp.symbols("x y")
    form = y**3-21*y*y*x+35*y*x*x-7*x**3
    centered = fixed_offset(7, 0).subs({A: (x-1)/2, B: (y-1)/2})
    require(sp.expand(8*centered-form+32*(7*x-3*y)) == 0)
    # For primitive (x,y), |form| divides 32*|form(3,7)|.
    bound = 32*abs(int(form.subs({x: 3, y: 7})))
    divisors = sp.divisors(bound)
    command = (
        "T=thueinit(x^3-21*x^2+35*x-7,1);\n"
        f"for(d=1,#{divisors},print(thue(T,{divisors}[d])));\n"
    )
    output = subprocess.run([gp, "-q", "-f"], input=command, capture_output=True,
                            text=True, check=True)
    lines = output.stdout.splitlines()
    require(not output.stderr and len(lines) == len(divisors))
    points = set()
    for d, line in zip(divisors, lines):
        for y0, x0 in ast.literal_eval(line):
            require(y0**3-21*y0*y0*x0+35*y0*x0*x0-7*x0**3 == d)
            numerator = 32*(7*x0-3*y0)
            if gcd(x0, y0) != 1 or numerator <= 0 or numerator % d:
                continue
            g = isqrt(numerator//d)
            if g*g*d == numerator and g*x0 % 2 and g*y0 % 2:
                for sign in (-1, 1):
                    points.add(((sign*g*x0-1)//2, (sign*g*y0-1)//2))
    points = {(a, b) for a, b in points if a % 2 == 0 and b % 2 == 1}
    points |= {(b, a) for a, b in points}
    for a, b in points:
        require(fixed_offset(7, a % 2).subs({A: a, B: b}) == 0)
        if min(a, b) >= 0 and a+b >= 7:
            require(coeff(a, b, (a+b-7)//2) == 0)
    print("m=7 admissible-parity integer points:", sorted(points))
    print("m=7 points in 0 <= A <= k:", sorted(
        (a, b, (a+b-7)//2) for a, b in points if a >= 0 and b-a >= 7
    ))


def evaluate(coefficients, value):
    result = 0
    for coefficient in coefficients:
        result = result*value+coefficient
    return result


def shifted(coefficients, shift):
    """Return the coefficients of f(x+shift), in descending order."""
    n = len(coefficients)
    result = coefficients.copy()
    for i in range(1, n):
        for j in range(1, n+1-i):
            result[j] += shift*result[j-1]
    return result


def integer_roots(coefficients, low):
    """All integer roots >= low, using a Cauchy bound and open-interval Descartes."""
    lead = abs(coefficients[0])
    high = 1+max((abs(c)+lead-1)//lead for c in coefficients[1:])
    if high < low:
        return []
    roots = set()
    intervals = [(low, high)]
    while intervals:
        left, right = intervals.pop()
        if right-left <= 8:
            roots.update(x for x in range(left, right+1) if evaluate(coefficients, x) == 0)
            continue
        width = right-left
        scaled = [c*width**(len(coefficients)-1-i)
                  for i, c in enumerate(shifted(coefficients, left))]
        transformed = shifted(scaled[::-1], 1)
        signs = {c > 0 for c in transformed if c}
        if len(signs) <= 1:
            roots.update(x for x in (left, right) if evaluate(coefficients, x) == 0)
            continue
        middle = (left+right)//2
        intervals.extend(((left, middle), (middle, right)))
    return sorted(roots)


def asymptotic_root_finder(leading, correction, center_for):
    """Use asymptotic root positions only as hints for exact sign checks."""
    scale = 10**26
    guesses = []
    for (left, right), _ in leading.intervals(eps=sp.Rational(1, scale)):
        alpha = (left+right)/2
        beta = -sp.sympify(correction).subs(leading.gen, alpha)/leading.diff().eval(alpha)
        guesses.append((int(scale*alpha), int(scale*beta)))
    require(len(guesses) == leading.degree())

    def roots(coefficients, value, low):
        brackets = []
        for alpha, beta in guesses:
            center = center_for(alpha, beta, value, scale)
            left, right = center-1, center+2
            if (brackets and left <= brackets[-1][1]
                    or evaluate(coefficients, left)*evaluate(coefficients, right) >= 0):
                return integer_roots(coefficients, low)
            brackets.append((left, right))
        return [k for left, right in brackets for k in range(max(low, left+1), right)
                if evaluate(coefficients, k) == 0]

    return roots


def eight_root_finder():
    # N = 2k+m ~ alpha*m^2 + beta.
    x = sp.Symbol("x")
    leading = sp.Poly(105*x**4-420*x**3+210*x*x-28*x+1, x)
    correction = -1260*x**3+4200*x*x-1540*x+112
    return asymptotic_root_finder(leading, correction,
                                  lambda a, b, m, s: (a*m*m+b-m*s)//(2*s))


def offset_root_finder(f):
    # B ~ alpha*A + beta. Extract f_d(1,B) and f_{d-1}(1,B).
    polynomial = sp.Poly(f, A, B)
    degree = polynomial.total_degree()
    leading, correction = [
        sum(c*B**j for (i, j), c in polynomial.terms() if i+j == d)
        for d in (degree, degree-1)
    ]
    return asymptotic_root_finder(sp.Poly(leading, B), correction,
                                  lambda a, b, value, s: (a*value+b)//s)


def scan(f, parameter, variable, start, stop, step, lower, root_finder=None):
    polynomial = sp.Poly(f, variable)
    parameters = [
        [int(c) for c in sp.Poly(c, parameter).all_coeffs()]
        for c in polynomial.all_coeffs()
    ]
    require(len(parameters[0]) == 1 and parameters[0][0] != 0)
    allowed = []
    for modulus in SCAN_MODULI:
        residues = []
        for value in range(modulus):
            specialized = [evaluate(c, value) % modulus for c in parameters]
            residues.append(any(evaluate(specialized, root) % modulus == 0
                                for root in range(modulus)))
        if not all(residues):
            allowed.append((modulus, residues))
    allowed.sort(key=lambda entry: sum(entry[1])/sp.Integer(entry[0]))
    period = step
    offsets = [start % step]
    while allowed and period*allowed[0][0] <= 100_000:
        modulus, residues = allowed.pop(0)
        repeats = modulus//gcd(period, modulus)
        offsets = sorted(offset+i*period for i in range(repeats) for offset in offsets
                         if residues[(offset+i*period) % modulus])
        period *= repeats
    for base in range(start-start % period, stop+1, period):
        for offset in offsets:
            value = base+offset
            if value < start or value > stop:
                continue
            if not all(residues[value % modulus] for modulus, residues in allowed):
                continue
            specialized = [evaluate(c, value) for c in parameters]
            low = lower(value)
            roots = (integer_roots(specialized, low) if root_finder is None
                     else root_finder(specialized, value, low))
            for root in roots:
                yield value, root


def regression_checks():
    # An open root can occur even when one endpoint is a root.
    require(integer_roots([1, -13, 0], 0) == [0, 13])
    require(integer_roots([1, -27, 182, 0], 0) == [0, 13, 14])
    require(integer_roots([1, -40, 400, 0], 0) == [0, 20])
    for m in range(21):
        polynomials = [sp.lambdify((A, B), fixed_offset(m, p), "math") for p in (0, 1)]
        for a in range(12):
            for b in range(a+m, a+m+23, 2):
                k = (a+b-m)//2
                p, r = a % 2, b % 2
                a0, b0 = a//2, b//2
                d = factorial(a+b)//(factorial(a)*factorial(b))
                e = comb(a+b, k)
                if m >= p:
                    q = (m-p)//2
                    normalized = polynomials[p](a, b)
                    require(d*coeff(a, b, k)*2**q*factorial(a0)*factorial(b0)
                            == e*(-1)**a0*factorial(k)*normalized)
                else:
                    require(p == r and coeff(a, b, k) == 0)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--a-max", type=int, default=0)
    parser.add_argument("--m-max", type=int, default=0)
    parser.add_argument("--gp")
    args = parser.parse_args()
    regression_checks()
    curve_table()
    polynomial = degree_eight()
    families()
    if args.gp:
        seven(args.gp)
    if args.a_max:
        for m in range(9, 21):
            hits = []
            for p in (0, 1):
                f = fixed_offset(m, p)
                for a, b in scan(f, A, B, 10-p, args.a_max, 2, lambda a: a+m,
                                 root_finder=offset_root_finder(f)):
                    if (a+b-m) % 2 == 0:
                        triple = (a, b, (a+b-m)//2)
                        require(coeff(*triple) == 0)
                        hits.append(triple)
            print(f"m={m}, A=9..{args.a_max}, every k >= A: {hits}", flush=True)
    if args.m_max:
        hits = []
        for m, k in scan(polynomial, M, K, 9, args.m_max, 1, lambda m: 8,
                         root_finder=eight_root_finder()):
            triple = (8, 2*k+m-8, k)
            require(coeff(*triple) == 0)
            hits.append((m, triple))
        print(f"A=8, m=9..{args.m_max}, every k >= 8: {hits}")


if __name__ == "__main__":
    main()
