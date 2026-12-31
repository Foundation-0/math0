#!/usr/bin/env python3
"""Exact verifier for MANUSCRIPT.md (equiangular lines with angle arccos(1/a), a odd).

Integers and fractions.Fraction only.  Run:  python3 -I -B verify_equiangular.py [--json] [--fail-fast]
Unknown arguments are rejected with exit status 2.  Exit status 0 iff every check in EXPECTED_CHECKS
was registered once, passed, and visited exactly the pinned set of distinct cases.

Coverage.  Every check writes one key per case to a Ledger, after the case has been tested; the key
contains the data computed for that case.  main() rejects repeated keys and compares the number of
keys and the digest of the sorted keys with the manifest.  The proofs that run over lists of spectra
compare, in addition, the spectra they visited with a list produced by a second, separately written
enumeration (Hermite matrices and another search range instead of Sturm chains).
"""
import argparse
import ast
import hashlib
import json
import os
import sys
from fractions import Fraction as Fr
from functools import lru_cache
from itertools import combinations, product
from math import comb, gcd, isqrt


class Failure(Exception):
    pass


class CoverageError(Failure):
    """a case was omitted, repeated or invented; reported under manifest_guard"""


def need(cond, msg):
    if not cond:
        raise Failure(msg)


def ipow(base, exponent):
    """integer power; a negative exponent would silently produce a float"""
    need(type(exponent) is int and exponent >= 0, "exponent must be a non-negative integer")
    out = 1
    for _ in range(exponent):
        out *= base
    return out


def canonical(value):
    """text form of a case key; only exact types are accepted"""
    if type(value) is Fr:
        return "%d/%d" % (value.numerator, value.denominator)
    if type(value) is int or type(value) is str:
        return repr(value)
    if type(value) in (tuple, list):
        return "(" + ",".join(canonical(v) for v in value) + ")"
    raise Failure("inexact or unexpected value of type %s in a case key" % type(value).__name__)


class Ledger:
    """keys of the cases a check has really visited"""

    def __init__(self):
        self.keys = []

    def case(self, *key):
        self.keys.append(canonical(key))

    def digest(self):
        return hashlib.sha256("\n".join(sorted(self.keys)).encode()).hexdigest()[:16]


# ---------------------------------------------------------------- polynomials
# "high" polynomials: coefficient lists, leading coefficient first (Sturm part)
# "low"  polynomials: coefficient lists, constant term first (trace part)

def primitive(p):
    g = 0
    for c in p:
        g = gcd(g, c)
    return [c // g for c in p] if g > 1 else list(p)


def derivative(p):
    n = len(p) - 1
    return [c * (n - i) for i, c in enumerate(p[:-1])]


def sturm_chain(p):
    chain = [list(p), primitive(derivative(p))]
    while len(chain[-1]) > 1:
        a, b = list(chain[-2]), chain[-1]
        lead, size = b[0], abs(b[0])
        while len(a) >= len(b):
            a = [size * c for c in a]
            q = a[0] // lead
            for i, c in enumerate(b):
                a[i] -= q * c
            a = a[1:]
        while a and a[0] == 0:
            a = a[1:]
        if not a:
            break
        chain.append(primitive([-c for c in a]))
    return chain


def variations(values):
    count, last = 0, 0
    for v in values:
        if v:
            if last and (v > 0) != (last > 0):
                count += 1
            last = v
    return count


def at_minus_infinity(chain):
    return variations([q[0] * ipow(-1, len(q) - 1) for q in chain])


def all_roots_real(p):
    if len(p) <= 2:
        return True
    chain = sturm_chain(p)
    distinct = at_minus_infinity(chain) - variations([q[0] for q in chain])
    return distinct == (len(p) - 1) - (len(chain[-1]) - 1)


def evaluate(p, x):
    r = 0
    for c in p:
        r = r * x + c
    return r


def roots_below(p, x):
    """number of distinct real roots < x (x must not be a root)"""
    if len(p) == 1:
        return 0
    need(evaluate(p, x) != 0, "Sturm point is a root")
    chain = sturm_chain(p)
    return at_minus_infinity(chain) - variations([evaluate(q, x) for q in chain])


def without_root(p, r):
    """p divided by (x - r) as often as possible (r an integer, p high to low)"""
    p = list(p)
    while len(p) > 1 and evaluate(p, r) == 0:
        q = [p[0]]
        for c in p[1:-1]:
            q.append(q[-1] * r + c)
        p = q
    return p


def has_root_between_0_and_1(p):
    """exact: is there a real root in the open interval (0,1)?  Roots at 0 and 1 are divided out."""
    p = without_root(without_root(p, 0), 1)
    return len(p) > 1 and roots_below(p, 1) > roots_below(p, 0)


def positive_at_all_roots(p, poly):
    """exact: is poly(x) > 0 at every root x of p (all roots of p real)?  The numbers poly(x) are
    real, so they are all positive iff all their elementary symmetric functions are."""
    g = len(p) - 1
    moments, power = [Fr(g)], [1]
    for _ in range(g):
        power = mul(power, poly)
        s = power_sums(p, len(power))
        moments.append(sum(c * s[j] for j, c in enumerate(power)))
    e = [Fr(1)]
    for k in range(1, g + 1):
        e.append(sum(ipow(-1, i - 1) * e[k - i] * moments[i] for i in range(1, k + 1)) * Fr(1, k))
    return all(v > 0 for v in e)


def mul(u, v):
    w = [0] * (len(u) + len(v) - 1)
    for i, a in enumerate(u):
        for j, b in enumerate(v):
            w[i + j] += a * b
    return w


def add(u, v, s=1):
    k = max(len(u), len(v))
    return [(u[i] if i < len(u) else 0) + s * (v[i] if i < len(v) else 0) for i in range(k)]


# ------------------------------------------------- low-defect classification
# Lemma 2.3: exceptional factors have degree <= delta (n even), < delta + 7/5 (n odd).

def factors_of_degree(lead, k, s1, delta):
    """All integer polynomials of degree k, leading coefficient lead, root sum s1/lead, real
    roots, no root 0 or 1, sum over roots of x^2 - x equal to delta.  Every integer of the box is
    tested at every level; nothing relies on the admissible coefficients forming an interval."""
    t = Fr(s1, lead)
    p2 = delta + t
    if k * p2 < t * t:
        return
    e2 = lead * (t * t - p2) * Fr(1, 2)
    if k == 1:
        if t * t == p2 and t not in (0, 1):
            yield (lead, -s1)
        return
    if e2.denominator != 1:
        return
    mean = p2 * Fr(1, k)

    def truncated(coeffs):
        j = len(coeffs) - 1
        return primitive([coeffs[i] * comb(k - i, j - i) for i in range(j + 1)])

    def extend(coeffs):
        j = len(coeffs)
        if j == k + 1:
            if evaluate(coeffs, 0) != 0 and evaluate(coeffs, 1) != 0:
                yield tuple(coeffs)
            return
        square = (lead * comb(k, j)) ** 2 * ipow(mean, j)
        box = isqrt(square.numerator // square.denominator)
        for c in range(-box, box + 1):
            if all_roots_real(truncated(coeffs + [c])):
                yield from extend(coeffs + [c])
    base = [lead, -s1, int(e2)]
    if all_roots_real(truncated(base)):
        yield from extend(base)


def factors_up_to(lead, delta, top):
    out = [(1,)] if (lead == 1 and delta == 0) else []
    for k in range(1, top + 1):
        reach = 1
        while reach * reach <= 4 * k * (k + 4 * abs(delta) + 4):
            reach += 1
        for s1 in range(-lead * reach, lead * reach + 1):
            if lead == 2 and s1 % 2 == 0:
                continue
            out.extend(factors_of_degree(lead, k, s1, delta))
    return tuple(out)


@lru_cache(maxsize=None)
def factors(lead, delta):
    top = int(delta) if lead == 1 else int(delta + Fr(7, 5))
    return factors_up_to(lead, delta, top)


def power_sums(p, top):
    n = len(p) - 1
    e = [Fr(ipow(-1, i) * p[i], p[0]) for i in range(n + 1)] + [Fr(0)] * (top + 1)
    s = [Fr(n)]
    for k in range(1, top + 1):
        s.append(sum(ipow(-1, i - 1) * e[i] * s[k - i] for i in range(1, k))
                 + ipow(-1, k - 1) * k * e[k])
    return s


# ------------------------------------------------------- second enumeration
# Written separately from the code above: real-rootedness by positive semidefinite Hermite matrices,
# range of the root sum from q(0), q(1) != 0 instead of the degree-dependent reach.

def is_psd(matrix):
    """symmetric integer matrix: fraction-free (Bareiss) elimination, exact divisions"""
    h, last = [list(r) for r in matrix], 1
    while h:
        top = h[0]
        pivot = top[0]
        if pivot < 0 or (pivot == 0 and any(top)):
            return False
        if pivot:
            h = [[(pivot * r[j] - r[0] * top[j]) // last for j in range(1, len(top))] for r in h[1:]]
            last = pivot
        else:
            h = [r[1:] for r in h[1:]]
    return True


def hermite_real_rooted(p):
    """all roots of p (high to low) real?  p is replaced by the monic polynomial of lead * x"""
    k = len(p) - 1
    q = [1] + [p[j] * ipow(p[0], j - 1) for j in range(1, k + 1)]
    s = [k]
    for j in range(1, 2 * k - 1):
        s.append(-(j * q[j] if j <= k else 0) - sum(q[i] * s[j - i] for i in range(1, min(j, k + 1))))
    return is_psd([[s[i + j] for j in range(k)] for i in range(k)])


@lru_cache(maxsize=None)
def hermite_factors(lead, delta):
    """second, separately written enumeration of the exceptional factors of defect delta"""
    out = [(1,)] if (lead == 1 and delta == 0) else []
    for k in range(1, (int(delta) if lead == 1 else int(delta + Fr(7, 5))) + 1):
        for s1 in range(-lead * (int(abs(delta)) + 2), lead * (int(abs(delta)) + k + 2) + 1):
            t = Fr(s1, lead)
            square0, square1 = delta + t, delta - t + k        # sums of x^2 and of (x-1)^2
            if (lead == 2 and s1 % 2 == 0) or square0 <= 0 or square1 <= 0 or k * square0 < t * t:
                continue
            twice_e2 = lead * (t * t - square0)
            if twice_e2.denominator != 1 or twice_e2 % 2 != 0 or (k == 1 and twice_e2 != 0):
                continue
            layer = [(lead, -s1)] if k == 1 else [(lead, -s1, int(twice_e2) // 2)]
            for j in range(3, k + 1):
                box = 0
                while (box + 1) ** 2 * ipow(k * square0.denominator, j) \
                        <= (lead * comb(k, j)) ** 2 * ipow(square0.numerator, j):
                    box += 1
                grown = []
                for head in layer:
                    for c in range(-box, box + 1):
                        cut = list(head) + [c]                  # (k-j)-th derivative, up to a factor
                        for _ in range(k - j):
                            cut.append(0)
                        for _ in range(k - j):
                            cut = derivative(cut)
                        if hermite_real_rooted(cut):
                            grown.append(head + (c,))
                layer = grown
            out.extend(p for p in layer if p[-1] != 0 and sum(p) != 0 and hermite_real_rooted(p))
    return tuple(out)



# ------------------------------------------------------------------- spectra
# N = (S + aI)/2 has nullity n-d and d positive eigenvalues nu; x = nu - m.

def centre(n, d, a):
    p1, p2 = Fr(a * n, 2), Fr(n * (n - 1 + a * a), 4)
    base = (a * n) // (2 * d)
    delta, m = min((p2 - (2 * k + 1) * p1 + d * k * (k + 1), k) for k in range(base - 1, base + 2))
    return delta, m, p1 - d * m


def spectra(n, d, a):
    """(exceptional factor, multiplicity of x=0, multiplicity of x=1)"""
    delta, m, excess = centre(n, d, a)
    out = []
    for p in factors(1 + n % 2, delta):
        g = len(p) - 1
        ones = excess - (Fr(-p[1], p[0]) if g else 0)
        zeros = d - g - ones
        if ones.denominator == 1 and ones >= 0 and zeros >= 0:
            out.append((p, int(zeros), int(ones)))
    return out


@lru_cache(maxsize=None)
def certified_spectra(n, d, a):
    """the set spectra(n, d, a) must equal, rebuilt from the traces of S and S^2 and the second
    enumeration: {(factor, multiplicity of c, multiplicity of c+2)}"""
    best = None
    for c in range(-a, 2 * n + a, 2):
        # sum over the d eigenvalues theta > -a of (theta-c)(theta-c-2), divided by 4
        value = Fr(n * (n - 1) - (n - d) * a * a - (2 * c + 2) * a * (n - d) + d * c * (c + 2), 4)
        if best is None or value < best[0]:
            best = (value, c)
    delta, c = best
    found = set()
    for p in hermite_factors(1 if n % 2 == 0 else 2, delta):
        g = len(p) - 1
        exceptional = (Fr(-2 * p[1], p[0]) if g else Fr(0)) + g * c
        # c*zeros + (c+2)*ones + exceptional = a(n-d)  and  zeros + ones = d - g
        ones = (a * (n - d) - exceptional - c * (d - g)) * Fr(1, 2)
        if ones.denominator == 1 and 0 <= ones <= d - g:
            found.add((p, d - g - int(ones), int(ones)))
    return frozenset(found)


def exact_cover(visited, n, d, a):
    """visited must list every certified spectrum exactly once"""
    where = "(n,d,a)=(%d,%d,%d)" % (n, d, a)
    if len(set(visited)) != len(visited):
        raise CoverageError("repeated spectrum at %s" % where)
    if set(visited) != certified_spectra(n, d, a):
        raise CoverageError("spectra visited at %s differ from the certified set" % where)
    return visited


def trace_of(spectrum, poly):
    """sum of poly(x) over the d nonzero eigenvalues of N"""
    p, zeros, ones = spectrum
    s = power_sums(p, len(poly)) if len(p) > 1 else [Fr(0)] * (len(poly) + 1)
    return sum(c * (s[j] + ones + (zeros if j == 0 else 0)) for j, c in enumerate(poly))


def f0(m):
    return mul([2 * m, 2], [0, 1])          # 2 N (N-m)


def f1(m):
    return mul([2 * m, 2], [1, -1])         # 2 N (m+1-N)


def fx(m):
    return mul(f0(m), [-1, 1])              # 2 N (N-m)(N-m-1)


# -------------------------------------------------------------- obstructions

def relative_bound(d, a):
    return d * (a * a - 1) // (a * a - d)


def beats_relative_bound(n, d, a):
    return n * (a * a - d) > d * (a * a - 1)


def unit_diagonal(n, m, al, be, spectrum):
    """Theorem 4.1"""
    for diag, poly in ((al, f0(m)), (be, f1(m))):
        if diag == 1 and 2 * trace_of(spectrum, mul(poly, poly)) < n * n:
            return True
    return False


def unit_diagonal_analytic(n, m, delta):
    """Theorem 4.2 (beta = 1, any defect): n^2/2 > 2mn + 5 delta ((m + sqrt(5 delta)/2)^2 - 1/4).
    With r = 5 delta this is  n^2/2 - 2mn - r(m^2 + r/4 - 1/4) > r m sqrt(r), decided by squaring."""
    need(delta.denominator == 1 and delta >= 0 and m >= 1, "Theorem 4.2 needs an integral defect >= 0, m >= 1")
    r = 5 * int(delta)
    left = 2 * n * n - 8 * m * n - r * (4 * m * m + r - 1)      # both sides multiplied by 4
    return left > 0 and left * left > 16 * r * r * m * m * r


def odd_diagonal(n, d, al, be, ones):
    """Theorem 4.3 (delta = 0, n = 2 mod 4)"""
    for g, rank in ((al, ones), (be, d - ones)):
        if g % 2 == 1 and rank * (n + g * g - 1) > g * g * n:
            return True
    return False


def zero_weight_profiles(n, theta, rho, rank, trace):
    """Theorem 4.4: the profiles (q, W) that survive"""
    total = 2 * theta - 4
    keep = []
    for q in range(0, total + 1, 2):
        for within in range(0, total - q + 1, 4):
            cross = total - within
            if (cross - q) % 8 == 0 and 2 * cross + within >= 4 * rho:
                if 2 * (n - q) - (trace - q) <= 2 * rank * (1 + within // 4):
                    keep.append((q, within))
    return keep


def zero_weight(n, m, al, be, c, spectrum):
    p, zeros, ones = spectrum
    trace = trace_of(spectrum, fx(m))
    if trace >= n or has_root_between_0_and_1(p):
        return False
    for g, theta, rho, rank in ((al, 2 * m + 2, c + 2, ones), (be, 2 * m, c, zeros)):
        if g == 2 and n > 2 * (2 * theta - 4):
            if not zero_weight_profiles(n, theta, rho, rank, trace):
                return True
    return False


def cubic_trace(n, m, spectrum):
    """Theorem 5.2"""
    if has_root_between_0_and_1(spectrum[0]):
        return False
    return 4 * trace_of(spectrum, fx(m)) < n


def kappa_branches(n, m, k0, k1, spectrum):
    """Theorem 5.3: the indices j for which kappa_j = 3 and lambda_min(M_j) > -slack, i.e. (7) fails.
    M_j has the eigenvalue 0 on ker N and poly(x) on the eigenvectors of N."""
    p, zeros, ones = spectrum
    hit = []
    for j, k, poly in ((0, k0, f0(m)), (1, k1, f1(m))):
        big = [2 * c for c in poly]
        slack = Fr(1, 2 * n) * (3 * n * n - trace_of(spectrum, mul(big, big)))
        lifted = add(big, [slack])
        if k == 3 and slack > 0 and (zeros == 0 or lifted[0] > 0) and (ones == 0 or sum(lifted) > 0) \
                and positive_at_all_roots(p, lifted):
            hit.append(j)
    return tuple(hit)


def kappa_three(n, m, k0, k1, spectrum):
    return kappa_branches(n, m, k0, k1, spectrum) != ()


# Search cutoffs of the generic engine: above these defects the engine answers None ("not
# excluded"), so the cutoffs can only weaken the tables, never make a bound wrong.
MAX_DEFECT_EVEN = 6
MAX_DEFECT_ODD = 4


def verify_consumption(consumed, covered, n, d, a):
    """Post-loop verification of the spectral consumption ledger: the spectra actually tested
    must be exactly the certified list, in order, without duplicates or substitutions."""
    where = "(n,d,a)=(%d,%d,%d)" % (n, d, a)
    if [s for s, _ in consumed] != covered:
        raise CoverageError("spectral order or substitution at %s" % where)
    if len(set(s for s, _ in consumed)) != len(consumed):
        raise CoverageError("duplicate spectrum consumed at %s" % where)
    if exact_cover([s for s, _ in consumed], n, d, a) != [s for s, _ in consumed]:
        raise CoverageError("exact_cover bijection failure at %s" % where)
    return "".join(sorted(set(r for _, r in consumed)))


def obstruction(n, d, a):
    """reason why n lines of angle 1/a cannot span exactly R^d, or None"""
    if beats_relative_bound(n, d, a):
        return "R"
    delta, m, excess = centre(n, d, a)
    c = 2 * m - a
    if n % 2 == 0:
        if delta < 0:
            return "P"
        al = (n - 1 - a * c) // 2
        be = a - al
        if delta == 0 and n % 4 == 2 and odd_diagonal(n, d, al, be, int(excess)):
            return "D"
        if not {1, 2} & {al, be}:
            return None
        if delta > MAX_DEFECT_EVEN:
            return None
        expected = spectra(n, d, a)
        covered = exact_cover(expected, n, d, a)
        if covered != expected:
            raise CoverageError("exact_cover altered the list at (n,d,a)=(%d,%d,%d)" % (n, d, a))
        consumed = []
        survival = False
        pending = None
        try:
            for s in covered:
                if unit_diagonal(n, m, al, be, s):
                    consumed.append((s, "U"))
                elif zero_weight(n, m, al, be, c, s):
                    consumed.append((s, "Z"))
                else:
                    survival = True
                    return None
        except Exception as error:
            pending = error
            raise
        finally:
            if pending is None and not survival and len(consumed) != len(covered):
                raise CoverageError("incomplete spectral consumption at (n,d,a)=(%d,%d,%d): %d of %d"
                                    % (n, d, a, len(consumed), len(covered)))
        return verify_consumption(consumed, covered, n, d, a)
    if delta < Fr(-1, 4):
        return "P"
    if delta == Fr(-1, 4):
        return "P" if 2 * m + 1 < n else None
    if delta > MAX_DEFECT_ODD:
        return None
    k0 = n - 1 - a * c
    k1 = 2 * a - k0
    expected = spectra(n, d, a)
    covered = exact_cover(expected, n, d, a)
    if covered != expected:
        raise CoverageError("exact_cover altered the list at (n,d,a)=(%d,%d,%d)" % (n, d, a))
    consumed = []
    survival = False
    pending = None
    try:
        for s in covered:
            if cubic_trace(n, m, s):
                consumed.append((s, "C"))
            elif kappa_three(n, m, k0, k1, s):
                consumed.append((s, "K"))
            else:
                survival = True
                return None
    except Exception as error:
        pending = error
        raise
    finally:
        if pending is None and not survival and len(consumed) != len(covered):
            raise CoverageError("incomplete spectral consumption at (n,d,a)=(%d,%d,%d): %d of %d"
                                % (n, d, a, len(consumed), len(covered)))
    return verify_consumption(consumed, covered, n, d, a)


def upper_bound(d, a):
    """(bound, reasons): descend from the relative bound, ruling out every rank r <= d"""
    n, reasons = relative_bound(d, a), []
    while n > d:
        found = [obstruction(n, r, a) for r in range(d, 0, -1)]
        if None in found:
            break
        reasons.append(found[0])
        n -= 1
    return n, "".join(reasons)


# --------------------------------------------------------------- matrices

def seidel_from_bits(n, bits):
    s = [[0] * n for _ in range(n)]
    for k, (i, j) in enumerate(combinations(range(n), 2)):
        s[i][j] = s[j][i] = -1 if (bits >> k) & 1 else 1
    return s


def representatives(n):
    """one Seidel matrix from every switching class (vertex 0 isolated), with repetitions"""
    for bits in range(1 << comb(n - 1, 2)):
        yield seidel_from_bits(n, bits << (n - 1))


def matmul(x, y):
    cols = list(zip(*y))
    return [[sum(p * q for p, q in zip(r, c)) for c in cols] for r in x]


def shifted(s, k):
    return [[v + (k if i == j else 0) for j, v in enumerate(r)] for i, r in enumerate(s)]


def char_poly(x):
    """Faddeev-LeVerrier, coefficients high to low"""
    n = len(x)
    out, aux = [1], [[0] * n for _ in range(n)]
    for k in range(1, n + 1):
        aux = matmul(x, shifted(aux, out[-1]))
        out.append(-sum(aux[i][i] for i in range(n)) // k)
    return out


def rank(x):
    x = [[Fr(v) for v in r] for r in x]
    r = 0
    for col in range(len(x[0])):
        piv = next((i for i in range(r, len(x)) if x[i][col] != 0), None)
        if piv is None:
            continue
        x[r], x[piv] = x[piv], x[r]
        inv = 1 // x[r][col] if x[r][col] in (1, -1) else Fr(x[r][col].denominator, x[r][col].numerator)
        for i in range(r + 1, len(x)):
            if x[i][col] != 0:
                f = x[i][col] * inv
                x[i] = [p - f * q for p, q in zip(x[i], x[r])]
        r += 1
    return r


def degrees(s):
    return [sum(1 for v in r if v == -1) for r in s]


def quadratic_form(k, elliptic):
    def q(x):
        b = [(x >> i) & 1 for i in range(2 * k)]
        return (sum(b[2 * i] * b[2 * i + 1] for i in range(k)) + (b[0] + b[1] if elliptic else 0)) % 2
    return q


def nonsingular_points_system(k, elliptic):
    q = quadratic_form(k, elliptic)
    pts = [x for x in range(ipow(4, k)) if q(x) == 1]
    return [[0 if x == y else -ipow(-1, (q(x ^ y) + q(x) + q(y)) % 2) for y in pts] for x in pts]


def affine_system(k):
    q = quadratic_form(k, False)
    size = ipow(4, k)
    return [[0 if x == y else -ipow(-1, q(x ^ y)) for y in range(size)] for x in range(size)]


def paley_conference_50():
    field = [(u, v) for u in range(7) for v in range(7)]      # F_7(i), i^2 = -1
    squares = {((u * u - v * v) % 7, (2 * u * v) % 7) for u, v in field if (u, v) != (0, 0)}
    s = [[0] * 50 for _ in range(50)]
    for i, x in enumerate(field):
        s[0][i + 1] = s[i + 1][0] = 1
        for j, y in enumerate(field):
            if i != j:
                diff = ((x[0] - y[0]) % 7, (x[1] - y[1]) % 7)
                s[i + 1][j + 1] = 1 if diff in squares else -1
    return s


# ------------------------------------------------------------------- checks
CHECKS = {}
REGISTERED = []                 # every registration, so that a repeated one is visible


def check(fn):
    REGISTERED.append(fn.__name__)
    CHECKS[fn.__name__] = fn
    return fn


PROGRAMS = ("verify_equiangular.py", "mutate_equiangular.py", "run_r4.py")
ALLOWED_IMPORTS = frozenset((
    "argparse", "ast", "concurrent.futures", "fractions", "functools", "hashlib", "itertools", "json", "math",
    "os", "runpy", "subprocess", "sys"))
EXACT_MATH = frozenset(("comb", "gcd", "isqrt"))
FORBIDDEN_NAMES = frozenset((
    "float", "complex", "pow", "eval", "exec", "compile", "getattr", "__import__", "truediv", "itruediv",
    "__truediv__", "__rtruediv__", "__itruediv__", "__pow__", "__rpow__", "__float__", "__complex__", "fromhex", "fsum"))


def hygiene(source):
    """The same dictionary for each of the three programs; every entry must be 0.  This is a check
    of the source as written, not a sandbox: it does not claim to stop deliberately hidden code."""
    found = {"bare_assert": 0, "true_division": 0, "inexact_literal": 0, "unsafe_power": 0,
             "forbidden_name": 0, "forbidden_import": 0}
    for node in ast.walk(ast.parse(source)):
        if isinstance(node, ast.Assert):
            found["bare_assert"] += 1
        elif isinstance(node, ast.Div):
            found["true_division"] += 1
        elif isinstance(node, ast.Constant) and type(node.value).__name__ in ("float", "complex"):
            found["inexact_literal"] += 1
        elif isinstance(node, ast.AugAssign) and isinstance(node.op, ast.Pow):
            found["unsafe_power"] += 1
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            # only a literal integer exponent >= 0 (a parsed Constant is never negative)
            if not (isinstance(node.right, ast.Constant) and type(node.right.value) is int):
                found["unsafe_power"] += 1
        elif isinstance(node, ast.Name) and node.id in FORBIDDEN_NAMES:
            found["forbidden_name"] += 1
        elif isinstance(node, ast.Attribute) and node.attr in FORBIDDEN_NAMES:
            found["forbidden_name"] += 1
        elif isinstance(node, ast.Import):
            found["forbidden_import"] += sum(1 for x in node.names
                                             if x.name not in ALLOWED_IMPORTS or x.name == "math")
        elif isinstance(node, ast.ImportFrom):
            allowed = node.level == 0 and node.module in ALLOWED_IMPORTS
            found["forbidden_import"] += sum(1 for x in node.names if not allowed or x.name in FORBIDDEN_NAMES
                                             or (node.module == "math" and x.name not in EXACT_MATH))
    return found


def program_source(name):
    """text of one of the programs; the mutation runner injects the verifier's own text"""
    injected = globals().get("__verifier_source__")
    if name == PROGRAMS[0] and injected is not None:
        return injected
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), name), encoding="utf-8") as handle:
        return handle.read()


@check
def source_lint(log):
    for name in PROGRAMS:
        found = hygiene(program_source(name))
        need(not any(found.values()), "%s: %s" % (name, found))
        log.case(name, sorted(found.items()))


@check
def lemma_type2(log):
    """Lemma 2.1 on every switching class of order 4, 5, 6"""
    for n in (4, 5, 6):
        for index, s in enumerate(representatives(n)):
            chi = char_poly(shifted(s, 7))
            good = sum(1 for i in range(1, n + 1) if chi[i] % ipow(2, i - n % 2) == 0)
            need(good == n, "type-2 congruence fails")
            need(n % 2 == 0 or chi[1] % 2 == 1, "odd order: trace must be odd")
            log.case(n, index, chi, good)


@check
def irrational_example(log):
    """2K_4 + 4K_1: smallest eigenvalue -7, even order, and two irrational eigenvalues 2 +- sqrt(33)"""
    n, s = 12, seidel_from_bits(12, 0)
    for i, j in combinations(range(8), 2):
        if i // 4 == j // 4:
            s[i][j] = s[j][i] = -1
    chi = char_poly(s)
    quadratic = [1, -4, -29]
    want = quadratic
    for root, times in ((-7, 1), (1, 6), (-1, 3)):
        for _ in range(times):
            want = mul(want, [1, -root])
    need(chi == want, "characteristic polynomial")
    need(quadratic[1] ** 2 - 4 * quadratic[2] == 4 * 33 and isqrt(33) ** 2 != 33, "2 +- sqrt(33), irrational")
    need(is_psd(shifted(s, 7)) and rank(shifted(s, 7)) == 11, "smallest eigenvalue is -7, simple")
    shift = char_poly(shifted(s, 7))
    need(all(shift[i] % ipow(2, i) == 0 for i in range(n + 1)), "(S+7I)/2 has integral characteristic polynomial")
    log.case(n, chi, shift)


# number of exceptional factors by degree 0, 1, 2, ...
HISTOGRAMS = {
    (1, Fr(0)): (1,), (1, Fr(2)): (0, 2, 1), (1, Fr(4)): (0, 0, 7, 4, 1), (1, Fr(6)): (0, 2, 3, 20, 14, 4, 1),
    (2, Fr(-1, 4)): (0, 1), (2, Fr(3, 4)): (0, 2), (2, Fr(7, 4)): (0, 0, 4, 1), (2, Fr(11, 4)): (0, 0, 6, 6),
    (2, Fr(15, 4)): (0, 2, 2, 17, 10, 1)}


@check
def lemma_low_defect(log):
    """Lemma 2.3 and the complete lists of exceptional factors, by two enumerations"""
    term, total = Fr(1), Fr(1)
    for k in range(1, 9):
        term *= Fr(7, 5 * k)
        total += term
    need(total > 4, "exp(7/5) > 4")
    for (lead, delta), histogram in HISTOGRAMS.items():
        got = factors(lead, delta)
        need(len(got) == len(set(got)) == sum(histogram), "list size for defect %s: %d" % (delta, len(got)))
        need(tuple(sum(1 for p in got if len(p) == g + 1) for g in range(len(histogram))) == histogram, "degrees")
        for p in got:
            s = power_sums(p, 2)
            need(s[2] - s[1] == delta, "defect of a listed factor")
        second = hermite_factors(lead, delta)
        need(len(second) == len(set(second)) and set(second) == set(got), "the two enumerations differ")
        log.case(lead, delta, sorted(got))
    need(set(factors(2, Fr(3, 4))) == {(2, 1), (2, -3)}, "defect 3/4 list")
    need(set(factors(1, Fr(2))) == {(1, 1), (1, -2), (1, -1, -1)}, "defect 2 list")
    # nothing appears one degree beyond the bound
    for lead, delta, top in ((1, Fr(2), 3), (1, Fr(4), 5), (2, Fr(3, 4), 3)):
        need(len(factors_up_to(lead, delta, top)) == sum(HISTOGRAMS[(lead, delta)]), "degree bound")


@check
def oracle_low_degree(log):
    """third enumeration, degrees 1, 2, 3, monic only, through discriminants"""
    for delta in (2, 4, 6):
        want = set()
        for t in range(-12, 13):
            if t * t - t == delta:
                want.add((1, -t))
            e2, odd = divmod(t * t - t - delta, 2)
            if odd:
                continue
            if t * t - 4 * e2 >= 0 and e2 != 0 and 1 - t + e2 != 0:
                want.add((1, -t, e2))
            for e3 in range(-200, 201):
                b, c, d = -t, e2, -e3
                disc = 18 * b * c * d - 4 * b ** 3 * d + b * b * c * c - 4 * c ** 3 - 27 * d * d
                if disc >= 0 and d != 0 and 1 + b + c + d != 0:
                    want.add((1, b, c, d))
        got = {p for p in factors(1, Fr(delta)) if len(p) <= 4}
        need(got == want, "discriminant oracle disagrees at defect %d" % delta)
        for p in want:
            log.case(delta, p)


@check
def exact_root_tests(log):
    """the root predicates on polynomials whose roots are known, including roots very close to 0 and 1"""
    big = 10 ** 9
    cases = (
        ((2, -2000007, 1), True), ((1, -big, 1), True), ((big, -1), True), ((big, 1), False), ((big, 1 - big), True),
        ((big, -1 - big), False), ((1, 0), False), ((1, -1), False), ((1, -1, 0), False), ((2, -3, 1), True),
        ((2, -1, 0), True), ((1, -1, -1), False), ((4, -4, 1), True), ((1, 0, 1), False), ((1,), False))
    for p, answer in cases:
        need(has_root_between_0_and_1(p) == answer, "open interval test on %s" % (p,))
        log.case("interval", p, int(answer))
    # x^2 - x - 1 has the roots (1 +- sqrt 5)/2; h(x) = x + shift is positive at both iff shift > 0.618...
    for shift, answer in ((Fr(618, 1000), False), (Fr(619, 1000), True), (Fr(0), False)):
        need(positive_at_all_roots((1, -1, -1), [shift, Fr(1)]) == answer, "positivity at the roots")
        log.case("positive", shift, int(answer))
    # both ends of a quadratic: 4 - x^2 at the roots of (x-3)(x+1) and of (x+3)(x-1)
    for p, answer in (((1, -2, -3), False), ((1, 2, -3), False), ((1, 0, -1), True), ((1, -2), False),
                      ((1, 0, -9), False)):                     # -5 and -5: a positive product is not enough
        need(positive_at_all_roots(p, [4, 0, -1]) == answer, "two-sided positivity")
        log.case("two-sided", p, int(answer))


FIRST_ORDER = {(14, 19): (4, Fr(-1, 4)), (20, 33): (5, Fr(-9, 4)), (22, 39): (6, Fr(-9, 4)), (24, 46): (6, Fr(-4)),
               (26, 54): (7, Fr(-2)), (33, 99): (10, Fr(-33, 4)), (39, 187): (16, Fr(-17, 4)),
               (40, 213): (18, Fr(-21, 4))}


@check
def first_order_1_7(log):
    """Theorem 2.4 (known refinement) at angle 1/7"""
    for (d, n), pinned in FIRST_ORDER.items():
        need(relative_bound(d, 7) == n, "not the relative bound")
        delta, m, _ = centre(n, d, 7)
        if n % 2 == 0:
            need(delta < 0, "even case needs negative defect")
        else:
            need(delta < Fr(-1, 4) or (delta == Fr(-1, 4) and 2 * m + 1 < n), "odd case")
        need(pinned == (m, delta), "pinned centre")
        need(obstruction(n, d, 7) == "P", "engine route")
        log.case(d, n, m, delta)


@check
def odd_diagonal_1_7(log):
    """30 lines in R^19, 42 lines in R^23, 90 lines in R^32"""
    pinned = {(19, 30): (5, 9, 10, 3, 9), (23, 42): (6, 14, 9, 3, 9), (32, 90): (9, 5, 27, 1, 5)}
    for (d, n), (m, zeros, ones, g, rk) in pinned.items():
        need(spectra(n, d, 7)[:1] == [((1,), zeros, ones)], "spectrum data")
        exact_cover(spectra(n, d, 7), n, d, 7)
        delta, mm, _ = centre(n, d, 7)
        c = 2 * mm - 7
        need(delta == 0 and mm == m and n % 4 == 2, "data")
        need(-7 * (n - d) + c * zeros + (c + 2) * ones == 0, "trace of S")
        need(49 * (n - d) + c * c * zeros + (c + 2) ** 2 * ones == n * (n - 1), "trace of S^2")
        al = (n - 1 - 7 * c) // 2
        need((g, rk) in ((al, ones), (7 - al, zeros)), "odd diagonal and rank")
        need(rk * (n + g * g - 1) > g * g * n, "rank inequality")
        need(obstruction(n, d, 7) == "D", "engine route")
        log.case(d, n, zeros, ones, g, rk, rk * (n + g * g - 1) - g * g * n)


@check
def unit_diagonal_1_7(log):
    """132 lines in R^36: all 44 spectra"""
    n, d = 132, 36
    delta, m, _ = centre(n, d, 7)
    c = 2 * m - 7
    need((delta, m, c) == (6, 12, 17), "data")
    be = 7 - (n - 1 - 7 * c) // 2
    need(be == 1, "unit diagonal")
    visited, values = [], []
    for s in spectra(n, d, 7):
        need(trace_of(s, f1(m)) == n, "trace F1")
        value = trace_of(s, mul(f1(m), f1(m)))
        direct = 2 * m * n + 4 * trace_of(s, mul(mul([m, 1], [m - 1, 1]), [0, -1, 1]))
        need(value == direct, "trace identity")
        need(2 * value < n * n, "p^2+q^2 bound")
        visited.append(s)
        values.append(value)
        log.case(s, value)
    exact_cover(visited, n, d, 7)
    need((min(values), max(values)) == (5328, 8208), "range of the traces of F1^2")
    need(obstruction(n, d, 7) == "U", "engine route")


@check
def zero_weight_1_7(log):
    """82 lines in R^31: the three spectra"""
    n, d = 82, 31
    delta, m, _ = centre(n, d, 7)
    c = 2 * m - 7
    need((delta, m, c) == (2, 9, 11) and (n - 1 - 7 * c) == 4, "data")
    pinned = {(1, 1): (21, 9, 32), (1, -2): (24, 6, 44), (1, -1, -1): (22, 7, 38)}
    visited = []
    for p, zeros, ones in spectra(n, d, 7):
        trace = trace_of((p, zeros, ones), fx(m))
        need(pinned[p] == (zeros, ones, trace), "spectrum data")
        need(not has_root_between_0_and_1(p) and trace < n, "FX is PSD of small trace")
        need(n > 2 * (2 * 20 - 4), "zero-weight vertices lie in one class")
        need(zero_weight_profiles(n, 20, 13, ones, trace) == [], "surviving profile")
        # separate restatement of the final inequality of the proof
        gaps = [2 * n - trace - q - 2 * ones * min(Fr(6), 10 - Fr(q, 4)) for q in range(0, 37)]
        need(min(gaps) > 0, "capacity inequality")
        visited.append((p, zeros, ones))
        log.case((p, zeros, ones), trace, min(gaps))
    exact_cover(visited, n, d, 7)
    need(obstruction(n, d, 7) == "Z", "engine route")


@check
def cubic_trace_1_7(log):
    """69 lines in R^29: two spectra, traces 57 and 45"""
    n, d, m = 69, 29, 8
    visited, traces = [], {}
    for p, zeros, ones in spectra(n, d, 7):
        mu = 2 * Fr(-p[1], p[0]) + 9
        need(-7 * 40 + 9 * zeros + 11 * ones + mu == 0, "trace of S")
        value = (mu + 7) * (mu - 9) * (mu - 11)
        need(value == 4 * trace_of((p, zeros, ones), fx(m)), "rank one trace")
        need(0 <= value < n, "trace below n")
        traces[p] = value
        visited.append((p, zeros, ones))
        log.case((p, zeros, ones), mu, value)
    exact_cover(visited, n, d, 7)
    need(traces == {(2, -3): 57, (2, 1): 45}, "traces")
    need(obstruction(n, d, 7) == "C", "engine route")


@check
def kappa_three_1_7(log):
    """165 lines in R^38: all 32 spectra"""
    n, d = 165, 38
    delta, m, _ = centre(n, d, 7)
    c = 2 * m - 7
    need((delta, m, c) == (Fr(15, 4), 15, 23) and n - 1 - 7 * c == 3, "data")
    big = [2 * v for v in f0(m)]
    visited, slacks = [], []
    for s in spectra(n, d, 7):
        need(trace_of(s, big) == 3 * n, "trace M0")
        slack = Fr(1, 2 * n) * (3 * n * n - trace_of(s, mul(big, big)))
        # first proof: every root exceeds floor_x, and 4(m+x)x increases for x > -m/2
        floor_x = Fr(-7, 4) if 4 * slack > 371 else Fr(-1)
        need(evaluate(s[0], floor_x) != 0 and roots_below(s[0], floor_x) == 0, "root floor")
        need(4 * (m + floor_x) * floor_x + slack > 0, "lambda_min inequality")
        # second proof: symmetric functions of the eigenvalues
        need(kappa_branches(n, m, 3, 11, s) == (0,), "engine agrees")
        visited.append(s)
        slacks.append(slack)
        log.case(s, floor_x, slack)
    exact_cover(visited, n, d, 7)
    need((min(slacks), max(slacks)) == (Fr(14869, 165), Fr(19477, 165)), "range of the slack")
    need(obstruction(n, d, 7) == "K", "engine route")


@check
def kappa_one_dimension_30(log):
    """75 lines in R^30: the branch kappa_1 = 3 excludes 18 of the 32 spectra (the bound stays 75)"""
    n, d = 75, 30
    delta, m, _ = centre(n, d, 7)
    k0 = n - 1 - 7 * (2 * m - 7)
    need(delta == Fr(15, 4) and 14 - k0 == 3, "data")
    big = [2 * v for v in f1(m)]
    visited, excluded = [], 0
    for s in spectra(n, d, 7):
        branches = kappa_branches(n, m, k0, 3, s)
        # separate decision: 4(m+x)(1-x) + slack is decreasing for x >= 1, positive for -m < x <= 1
        slack = Fr(1, 2 * n) * (3 * n * n - trace_of(s, mul(big, big)))
        verdicts = {slack > 0 and len(s[0]) == 1} if slack <= 0 or len(s[0]) == 1 else set()
        chain = sturm_chain(s[0]) if len(s[0]) > 1 else []
        for r in (Fr(k, 128) for k in range(192, 385)):
            if slack > 0 and evaluate(s[0], r) != 0:
                value = 4 * (m + r) * (1 - r) + slack
                above = variations([evaluate(q, r) for q in chain]) - variations([q[0] for q in chain])
                if value > 0 and above == 0:
                    verdicts.add(True)
                if value <= 0 and above > 0:
                    verdicts.add(False)
        need(verdicts == {branches == (1,)}, "the two decisions differ")
        need(kappa_three(n, m, k0, 14 - k0, s) == (branches == (1,)), "generic kappa wrapper disagrees")
        excluded += branches == (1,)
        visited.append(s)
        log.case(s, slack, branches)
    exact_cover(visited, n, d, 7)
    need((len(visited), excluded) == (32, 18), "18 of 32")
    need(obstruction(n, d, 7) is None, "no bound is claimed")


TABLE_7 = {
    8: (9, ""), 9: (10, ""), 10: (12, ""), 11: (13, ""), 12: (15, ""), 13: (17, ""),
    14: (18, "P"), 15: (21, ""), 16: (23, ""), 17: (25, ""), 18: (27, ""), 19: (29, "D"),
    20: (32, "P"), 21: (36, ""), 22: (38, "P"), 23: (41, "D"), 24: (45, "P"), 25: (50, ""),
    26: (53, "P"), 27: (58, ""), 28: (64, ""), 29: (68, "C"), 30: (75, ""), 31: (81, "Z"),
    32: (89, "D"), 33: (98, "P"), 34: (108, ""), 35: (120, ""), 36: (131, "U"), 37: (148, ""),
    38: (164, "K"), 39: (186, "P"), 40: (212, "P"), 41: (246, ""), 42: (288, ""), 43: (344, "")}


@check
def table_1_7(log):
    for d, row in TABLE_7.items():
        found = upper_bound(d, 7)
        need(found == row, "dimension %d: %s" % (d, found))
        log.case(d, found)
    need(list(TABLE_7) == list(range(8, 44)), "dimension range")
    need(sum(1 for d, r in TABLE_7.items() if r[0] < relative_bound(d, 7)) == 15, "improved rows")


@check
def lower_ranks_1_7(log):
    """no smaller span can hold the excluded number of lines"""
    for d, (bound, _) in TABLE_7.items():
        if bound < relative_bound(d, 7):
            for r in range(1, d):
                need((bound + 1) * (49 - r) > 48 * r, "rank %d" % r)
                log.case(d, bound + 1, r)


WITNESS_18 = (0, 3, 4, 8, 9, 12, 15, 16, 17, 20, 21, 24, 28, 29, 30, 31, 33, 34)


def is_seidel(s):
    n = len(s)
    return all(len(r) == n for r in s) and all(
        s[i][i] == 0 and all(s[i][j] == s[j][i] and s[i][j] in (1, -1) for j in range(n) if j != i) for i in range(n))


def two_eigenvalue_rank(s, a):
    """checks (S+a)(S-b)=0 with b=(n-1)/a and returns rank(S+aI) = na/(a+b)"""
    n = len(s)
    b, rem = divmod(n - 1, a)
    need(rem == 0, "order")
    need(is_seidel(s), "Seidel matrix")
    prod = matmul(shifted(s, a), shifted(s, -b))
    need(all(v == 0 for r in prod for v in r), "quadratic equation")
    need(n * a % (a + b) == 0, "multiplicity")
    return n * a // (a + b)


@check
def exact_value_14(log):
    """18 lines of angle 1/7 spanning R^14: section of the 36-line system"""
    big = nonsingular_points_system(3, True)
    need(len(big) == 36 and two_eigenvalue_rank(big, 7) == 21, "ambient 36-line system")
    sub = [[big[i][j] for j in WITNESS_18] for i in WITNESS_18]
    need(len(set(WITNESS_18)) == 18 and is_seidel(sub), "distinct lines")
    need(rank(shifted(sub, 7)) == 14 and is_psd(shifted(sub, 7)), "rank")
    need(all(sum(r) == 1 for r in sub), "8-regular graph")
    need(upper_bound(14, 7)[0] == 18, "upper bound")
    for i, row in zip(WITNESS_18, sub):
        log.case(i, row)


@check
def tensor_construction_14(log):
    """the same parameters from Greaves-Koolen-Munemasa-Szollosi, Lemma 5.12 and the tensor formula
    of Proposition 5.11: S' = I + (C - I) x J_2, C = conference matrix of order 10 minus a point"""
    field = [(u, v) for u in range(3) for v in range(3)]       # F_3(i), i^2 = -1
    squares = {((u * u - v * v) % 3, (2 * u * v) % 3) for u, v in field if (u, v) != (0, 0)}
    core = [[0 if x == y else (1 if ((x[0] - y[0]) % 3, (x[1] - y[1]) % 3) in squares else -1) for y in field]
            for x in field]
    need(is_seidel(core) and all(sum(r) == 0 for r in core), "Paley core of order 9")
    square = matmul(core, core)
    need(square == [[8 if i == j else -1 for j in range(9)] for i in range(9)], "C^2 = 9I - J")
    double = [[(core[i // 2][j // 2] - (1 if i // 2 == j // 2 else 0)) + (1 if i == j else 0) for j in range(18)]
              for i in range(18)]
    need(is_seidel(double), "Seidel matrix of order 18")
    prod = shifted(double, 7)
    for shift in (1, -1, -5):
        prod = matmul(prod, shifted(double, shift))
    need(all(v == 0 for r in prod for v in r), "eigenvalues in -7, -1, 1, 5")
    need(rank(shifted(double, 7)) == 14 and is_psd(shifted(double, 7)), "rank")
    for i, row in enumerate(double):
        log.case(i, row)


@check
def tight_systems_1_7(log):
    for s, want in ((nonsingular_points_system(3, True), (36, 21)), (paley_conference_50(), (50, 25)),
                    (affine_system(3), (64, 28)), (nonsingular_points_system(4, False), (120, 35))):
        d = two_eigenvalue_rank(s, 7)
        need((len(s), d) == want, "parameters")
        need(upper_bound(d, 7)[0] == len(s), "tightness")
        log.case(len(s), d)


def in_t(poly_in_a):
    """substitute a = 18 t + 7"""
    out, power = [0], [1]
    for c in poly_in_a:
        out = add(out, [c * v for v in power])
        power = mul(power, [7, 18])
    return out


def nonneg(poly):
    return all(v >= 0 for v in poly)


def scaled(k, poly):
    return [k * v for v in poly]


@check
def infinite_family(log):
    """Theorem 1.1: a = 18t+7 with t >= 0, d = (6a^2-a+1)/9, n = (2a+1)(a-1)"""
    a, one = [0, 1], [1]
    n = mul([1, 2], [-1, 1])
    d9 = [1, -1, 6]
    m2 = [-3, 3]                                    # 2m

    def zero(p):
        return all(v == 0 for v in p)
    # beta = 1:  a(c+2) - (n-1) = 2 with c+2 = 2m-a+2
    need(zero(add(add(mul(a, add(add(m2, a, -1), [2])), add(n, one, -1), -1), [-2])), "beta")
    log.case("beta")
    # 36*delta = 9n(n-1+a^2) - 9(2m+1)*2an + d9*2m*(2m+2)   and  12 delta = (a-1)(a-7)
    dl = add(add(mul(scaled(9, n), add(add(n, one, -1), mul(a, a))),
                 mul(add(m2, one), mul([0, 18], n)), -1), mul(d9, mul(m2, add(m2, [2]))))
    need(zero(add(dl, scaled(3, mul([-1, 1], [-7, 1])), -1)), "defect")
    log.case("defect", dl)
    # excess T = (4a-1)(a-1)/6 and 0 <= T <= d
    ex = add(scaled(9, mul(a, n)), mul(d9, m2), -1)              # 18 T
    need(zero(add(ex, scaled(3, mul([-1, 4], [-1, 1])), -1)), "excess")
    need(nonneg(in_t(ex)) and nonneg(in_t(add(scaled(2, d9), ex, -1))), "excess range")
    log.case("excess", ex)
    # floor of the relative bound is n:  0 <= d(a^2-1) - n(a^2-d) < a^2 - d
    gap = add(mul(d9, [-1, 0, 1]), mul(n, add([0, 0, 9], d9, -1)), -1)
    need(zero(add(gap, [-2, 1, 1], -1)), "gap value")
    need(nonneg(in_t(gap)) and nonneg(in_t(add(add(add([0, 0, 9], d9, -1), gap, -1), one, -1))), "floor")
    log.case("floor", gap)
    # smaller ranks:  n a^2 > (d-1)(n + a^2 - 1)
    low = add(scaled(9, mul(n, mul(a, a))),
              mul(add(d9, [9], -1), add(add(n, mul(a, a)), one, -1)), -1)
    need(zero(add(low, mul([-1, 1], [16, 26]), -1)) and nonneg(in_t(low)) and in_t(low)[0] > 0, "lower ranks")
    log.case("lower ranks", low)
    # square root: 5 delta/4 <= ((a-4)/3)^2, i.e. 16(a-4)^2 - 180 delta >= 0, and a - 4 > 0
    third = [-4, 1]                                 # a - 4
    root = add(scaled(16, mul(third, third)), scaled(5, dl), -1)
    need(nonneg(in_t(root)) and nonneg(in_t(third)) and in_t(third)[0] > 0, "square root estimate")
    log.case("square root", root)
    # hence m + sqrt(5 delta)/2 <= w = m + (a-4)/3, 6w = 11a - 17
    six_w = add(scaled(3, m2), scaled(2, third))
    need(six_w == [-17, 11], "6w")
    # (8) follows from n(n-4m)/2 - 5 delta w^2 > 0; multiplied by 2592
    fin = add(scaled(1296, mul(n, add(n, scaled(2, m2), -1))), scaled(10, mul(dl, mul(six_w, six_w))), -1)
    need(nonneg(in_t(fin)) and in_t(fin)[0] > 0, "final inequality")
    log.case("final", fin)
    # the form printed in Section 6, after dropping a - 7 <= a - 1
    printed = add(scaled(216, mul([1, 2], [-5, 2])), scaled(5, mul(six_w, six_w)), -1)
    need(printed == [-2525, 142, 259] and nonneg(in_t(printed)) and in_t(printed)[0] > 0, "printed inequality")
    log.case("printed", printed)
    # instances, through the generic analytic obstruction
    first = []
    for t in range(0, 12):
        v = 18 * t + 7
        need((6 * v * v - v + 1) % 9 == 0, "dimension integral")
        dd, nn = (6 * v * v - v + 1) // 9, (2 * v + 1) * (v - 1)
        need(relative_bound(dd, v) == nn, "relative bound instance")
        delta, m, _ = centre(nn, dd, v)
        need(12 * delta == (v - 1) * (v - 7) and 2 * m == 3 * (v - 1), "instance centre")
        need(unit_diagonal_analytic(nn, m, delta), "instance obstruction")
        need(beats_relative_bound(nn, dd - 1, v), "instance lower rank")
        first.append((v, dd, nn - 1))
        log.case(v, dd, nn - 1, delta)
    need(first[:3] == [(7, 32, 89), (25, 414, 1223), (43, 1228, 3653)], "first members")


OTHER = {
    9: {37: (66, "C"), 43: (89, "D"), 47: (109, "D"), 48: (115, "U"), 49: (121, "Z"),
        53: (150, "C"), 58: (200, "C"), 60: (227, "U")},
    11: {47: (75, "U"), 51: (86, "C"), 52: (89, "D"), 58: (109, "D"), 71: (169, "Z"),
         73: (181, "D"), 82: (251, "U"), 84: (271, "Z"), 89: (332, "C"), 94: (416, "C")}}


@check
def other_angles(log):
    for a, top in ((9, 78), (11, 118)):
        found = {}
        for d in range(a + 1, top + 1):
            bound, why = upper_bound(d, a)
            if set(why) - {"P"}:
                found[d] = (bound, why)
            log.case(a, d, bound, why)
        need(found == OTHER[a], "angle 1/%d: %s" % (a, found))


@check
def prior_art_reductions(log):
    """hypotheses and conclusions of the published results from which the rows C, D and (11,84)
    also follow: [G, Cor. 4.6], [G, Cor. 2.8 with the row-norm argument], [GKMS, Thm. 5.25]"""
    rows = [(7, d, TABLE_7[d][0] + 1, TABLE_7[d][1]) for d in (19, 23, 29, 32)]
    rows += [(a, d, bound + 1, why) for a in OTHER for d, (bound, why) in OTHER[a].items()]
    for a, d, n, why in rows:
        delta, m, _ = centre(n, d, a)
        c = 2 * m - a
        todo = exact_cover(spectra(n, d, a), n, d, a)
        if why == "C":
            need(n % 2 == 1 and delta == Fr(3, 4), "defect 3/4")
            for p, zeros, ones in todo:
                need(len(p) == 2, "one exceptional eigenvalue")
                odd = 2 * Fr(-p[1], p[0]) + c
                need(odd.denominator == 1 and odd % 2 == 0 and zeros > 0 and ones > 0, "simple even eigenvalue")
                t1, t2, t3 = -a, c, c + 2
                sign = 1 if (odd - t1) * (odd - t2) * (odd - t3) > 0 else -1
                right = n + sign * (n * (n - 1) * (t1 + t2 + t3) + n * t1 * t2 * t3
                                    - (n - d) * ipow(t1, 3) - zeros * ipow(t2, 3) - ones * ipow(t3, 3))
                need(sign * odd ** 3 < right, "inequality of [G, Cor. 4.6] must fail")
                log.case(a, d, n, why, p, right - sign * odd ** 3)
        elif why == "D":
            need(n % 2 == 0 and delta == 0 and len(todo) == 1, "three eigenvalues")
            _, zeros, ones = todo[0]
            hits = [(abs(n - 1 - a * u) // 2, rk) for u, rk in ((c, ones), (c + 2, zeros))
                    if abs(n - 1 - a * u) % 4 == 2]
            need(any(rk * (n + g * g - 1) > g * g * n for g, rk in hits), "row norms of (S+aI)(S-uI)/2, all entries odd")
            log.case(a, d, n, why, hits)
        elif (a, d) == (11, 84):
            need(n == 272 and delta == 0 and todo == [((1,), 16, 68)] and c == 23, "spectrum -11, 23, 25")
            lam, mu, nu, mult = -11, 25, 23, 16
            need((lam + mu - n + 2) % 4 == 0 and abs(n - 1 + lam * mu) == 4, "hypotheses of [GKMS, Thm. 5.25]")
            need(nu > n // mult - 1, "conclusion must fail")
            log.case(a, d, n, why, nu, n // mult - 1)


KNOWN_5 = {14: 28, 15: 36, 16: 40, 17: 48, 18: 57, 19: 72, 20: 90, 21: 126, 22: 176, 23: 276}


@check
def baseline_1_5(log):
    """agreement with published results at angle 1/5 (KNOWN_5 is quoted, not proved here)"""
    got = {d: upper_bound(d, 5) for d in range(6, 24)}
    improved = {d: v for d, v in got.items() if v[0] < relative_bound(d, 5)}
    need(improved == {8: (10, "P"), 12: (21, "P"), 14: (29, "D"), 16: (41, "D"), 17: (50, "P"), 18: (60, "P")},
         "improved rows %s" % improved)
    for d, value in KNOWN_5.items():
        need(got[d][0] >= value, "bound contradicts a published value")
    need([d for d in KNOWN_5 if got[d][0] == KNOWN_5[d]] == [15, 21, 22, 23], "tight rows")
    for d, row in got.items():
        log.case(d, row)


EXTERNAL_SYSTEMS = ((3, 4, 6), (3, 5, 10), (3, 6, 16), (3, 7, 28)) + tuple((5, d, n) for d, n in KNOWN_5.items()) \
    + ((7, 10, 12), (7, 11, 13), (7, 43, 344))


@check
def external_parameter_controls(log):
    """no obstruction may fire on the parameters of a published system; the systems themselves are
    not reconstructed here (this includes the 344 lines of Taylor)"""
    for a, d, n in EXTERNAL_SYSTEMS:
        need(obstruction(n, d, a) is None, "obstruction fires on existing (%d,%d,%d)" % (a, d, n))
        log.case(a, d, n)


COROLLARY = {13: 18, 18: 29, 22: 41, 28: 68, 30: 81, 31: 89, 35: 131, 37: 164}


@check
def two_distance_corollary(log):
    """Corollary 7.1 (lift from R^D to R^(D+1)) and Remark 7.2 (the case s + t >= 0)"""
    def lift(s, t):
        need(s + t < 0 and -1 <= t < s < 1, "hypothesis")
        width = 2 - s - t
        cos2 = Fr(width.denominator * 2, width.numerator)
        sin2 = 1 - cos2
        need(0 < cos2 < 1, "lift exists")
        up, dn = cos2 * s + sin2, cos2 * t + sin2
        need(up == -dn and up * width == s - t, "opposite inner products")
        return up
    # ratio (2-s-t)/(s-t) = 7 means s = 1 - 3r, t = 1 - 4r with r = s - t; s + t < 0 means r > 2/7
    for r in (Fr(29, 100), Fr(3, 10), Fr(1, 3), Fr(3, 8), Fr(2, 5), Fr(9, 20), Fr(1, 2)):
        s, t = 1 - 3 * r, 1 - 4 * r
        need(2 - s - t == 7 * (s - t), "ratio 7")
        need(lift(s, t) == Fr(1, 7), "angle 1/7")
        log.case("ratio 7", s, t)
    for s, t in ((Fr(1, 10), Fr(-3, 10)), (Fr(1, 6), Fr(-1, 4)), (Fr(1, 5), Fr(-2, 5))):
        log.case("other ratio", s, t, lift(s, t))
    # s + t >= 0: 49 n^2 <= D n (n + 48), so n <= 48D/(49-D), which is never above the table
    for D, bound in COROLLARY.items():
        need(upper_bound(D + 1, 7)[0] == bound, "table")
        other = 48 * D // (49 - D)
        need(49 * (other + 1) > D * (other + 49) and 49 * other <= D * (other + 48), "largest n")
        need(other <= bound, "sign not needed for this dimension")
        log.case("dimension", D, bound, other)


def linear_bound_1_7(d):
    """Lemma 7.3: 1 + d + 27(d-1) = 28d - 26"""
    s, t = Fr(1, 8), Fr(-1, 6)
    top = Fr((1 - s).numerator * (s - t).denominator, (1 - s).denominator * (s - t).numerator)
    num, den = 1 - s * s, t * t - s * s
    bottom = Fr(num.numerator * den.denominator, num.denominator * den.numerator)
    need((top, bottom) == (3, 81), "eigenvalue range -81..3 on the complement of the all-ones vector")
    return 1 + d + int(bottom) // int(top) * (d - 1)


@check
def linear_bound(log):
    """Lemma 7.3 on explicit systems: the derived Gram matrix and its entrywise square"""
    for label, system in (("O-", nonsingular_points_system(3, True)), ("Paley", paley_conference_50())):
        size = len(system)
        d = two_eigenvalue_rank(system, 7)
        derived = [[48 if i == j else 7 * system[i][j] * system[0][i] * system[0][j] - 1 for j in range(1, size)]
                   for i in range(1, size)]
        need({v for r in derived for v in r} == {48, 6, -8}, "inner products 1/8 and -1/6")
        need(is_psd(derived) and rank(derived) <= d - 1, "derived system spans at most d - 1 dimensions")
        need(is_psd([[v * v for v in r] for r in derived]), "Schur square")
        need(size <= linear_bound_1_7(d), "bound")
        log.case(label, size, d, rank(derived), linear_bound_1_7(d))
    for d in (43, 100, 365, 1000):
        need(linear_bound_1_7(d) == 28 * d - 26 >= max(4 * (d - 1) // 3, 344 if d == 43 else 0), "known sizes")
        log.case(d, linear_bound_1_7(d))


@check
def sign_condition_witness(log):
    """Proposition 7.4: the 11011 lines of PG(5,3) give a two-distance set in R^364 with s = 1/4,
    t = 0, ratio 7 and s + t > 0 that is larger than N_{1/7}(365) <= 10194"""
    def normal(v):
        lead = next(c for c in v if c)
        return tuple(lead * c % 3 for c in v)
    points = [v for v in product(range(3), repeat=6) if any(v) and normal(v) == v]
    where = {v: i for i, v in enumerate(points)}
    lines = set()
    for u, v in combinations(points, 2):
        third = normal(tuple((x + y) % 3 for x, y in zip(u, v)))
        fourth = normal(tuple((x + 2 * y) % 3 for x, y in zip(u, v)))
        lines.add(tuple(sorted((where[u], where[v], where[third], where[fourth]))))
    D = len(points)
    # every pair of points lies in exactly one line, so two lines share at most one point
    joined = [set() for _ in points]
    through = [0] * D
    total = 0
    for line in lines:
        need(len(set(line)) == 4, "four points on a line")
        for x in line:
            through[x] += 1
        for x, y in combinations(line, 2):
            joined[x].add(y)
            joined[y].add(x)
            total += 1
    need(all(len(j) == D - 1 for j in joined) and total == comb(D, 2), "2-(364,4,1) design")
    # characteristic vectors divided by 2 are unit vectors; inner products |B n B'|/4 = 1/4 or 0
    s, t = Fr(1, 4), Fr(0)
    first = min(lines)
    need({len(set(first) & set(other)) for other in lines if other != first} == {0, 1}, "both values occur")
    need(s + t > 0 and 2 - s - t == 7 * (s - t), "ratio 7 and positive sum")
    need((D, len(lines)) == (364, 11011) and 12 * len(lines) == D * (D - 1), "parameters")
    need(linear_bound_1_7(D + 1) == 10194 < len(lines), "larger than N_{1/7}(D+1)")
    for x in range(D):
        log.case(x, points[x], through[x], len(joined[x]))
    log.case("size", D, len(lines), linear_bound_1_7(D + 1))


@check
def lemma_even_parity(log):
    """Lemma 3.1: F0, F1 integral, constant diagonals, parity pattern, parity of diag FX"""
    for n in (4, 6):
        for index, s in enumerate(representatives(n)):
            deg = degrees(s)
            for a, m in ((5, 4), (7, 6), (7, 9)):
                c = 2 * m - a
                b = shifted(s, a)
                m0 = matmul(b, shifted(s, -c))
                m1 = [[2 * u - v for u, v in zip(r, t)] for r, t in zip(b, m0)]
                last = shifted(s, -c - 2)
                cube = [sum(u * v for u, v in zip(m0[i], last[i])) for i in range(n)]
                al = Fr(n - 1 - a * c, 2)
                need(al.denominator == 1, "alpha not integral")
                pairs = [(i, j) for i in range(n) for j in range(n) if i != j]
                diagonal = sum(1 for i in range(n) if m0[i][i] == 2 * al and m1[i][i] == 2 * (a - al))
                even = sum(1 for i, j in pairs if m0[i][j] % 2 == 0 and m1[i][j] % 2 == 0)
                need(diagonal == n and even == len(pairs), "integrality or diagonal")
                parity0 = sum(1 for i, j in pairs if (m0[i][j] // 2 - al - deg[i] - deg[j]) % 2 == 0)
                need(parity0 == len(pairs), "parity of F0")
                parity1 = sum(1 for i, j in pairs if (m1[i][j] // 2 - (a - al) - deg[i] - deg[j]) % 2 == 0)
                need(parity1 == len(pairs), "parity of F1")
                need(all(v % 4 == 0 for v in cube), "FX diagonal not integral")
                bits = [(cube[i] // 4 + deg[i]) % 2 for i in range(n)]
                need(len(set(bits)) == 1, "FX diagonal parity")
                log.case(n, index, a, m, diagonal, even, parity0, parity1, bits)


@check
def lemma_odd_congruence(log):
    """Lemma 5.1: Euler switching, M0 = kappa_0 J and M1 = kappa_1 J (mod 4); diag Q odd"""
    for n, stride in ((5, 1), (7, 2003)):
        for bits in range(0, 1 << comb(n, 2), stride):
            s = seidel_from_bits(n, bits)
            flip = [d % 2 for d in degrees(s)]
            s = [[ipow(-1, flip[i] + flip[j]) * v for j, v in enumerate(r)] for i, r in enumerate(s)]
            need(all(d % 2 == 0 for d in degrees(s)), "Euler switching")
            for a, m in ((7, 8), (7, 15), (9, 8)):
                c = 2 * m - a
                b = shifted(s, a)
                m0 = matmul(b, shifted(s, -c))
                m1 = matmul(b, [[(c + 2 if i == j else 0) - v for j, v in enumerate(r)] for i, r in enumerate(s)])
                kappa0 = n - 1 - a * c
                kappa1 = 2 * a - kappa0
                good0 = sum(1 for r in m0 for v in r if (v - kappa0) % 4 == 0)
                need(good0 == n * n, "kappa_0 congruence")
                good1 = sum(1 for r in m1 for v in r if (v - kappa1) % 4 == 0)
                need(good1 == n * n, "kappa_1 congruence")
                need(all(m0[i][i] == kappa0 and m1[i][i] == kappa1 for i in range(n)), "constant diagonals")
                cube = matmul(m0, shifted(s, -c - 2))
                odd = sum(1 for i in range(n) if cube[i][i] % 2 == 1)
                need(odd == n, "diag Q parity")
                log.case(n, bits, a, m, good0, good1, odd)


@check
def constructed_controls(log):
    """no obstruction may fire on systems built in this program or on their leading sections"""
    for d, n in ((14, 18), (21, 36), (25, 50), (28, 64), (35, 120)):
        need(obstruction(n, d, 7) is None, "obstruction fires on existing (%d,%d,7)" % (d, n))
        log.case("system", d, n)
    for label, s in (("O-", nonsingular_points_system(3, True)), ("Paley", paley_conference_50()),
                     ("affine", affine_system(3))):
        for k in range(16, len(s) + 1, 6):
            sub = [r[:k] for r in s[:k]]
            d = rank(shifted(sub, 7))
            if d < k:
                need(obstruction(k, d, 7) is None, "obstruction fires on a section")
                delta, m, _ = centre(k, d, 7)
                need(delta >= 0, "defect of an existing even system")
                log.case(label, k, d, delta)


# (check, kind, number of cases, digest of the sorted case keys)
EXPECTED_CHECKS = (
    ("source_lint", "source", 3, "f5e24dd7ca4227ba"),
    ("lemma_type2", "lemma", 1096, "c76585c38aa82964"),
    ("irrational_example", "lemma", 1, "1a0bea491a05d484"),
    ("lemma_low_defect", "lemma", 9, "0db7bd2eadbcb1f0"),
    ("oracle_low_degree", "lemma", 39, "0505ffb4f6bc2822"),
    ("exact_root_tests", "lemma", 23, "01d0e1c7a741c058"),
    ("first_order_1_7", "proof", 8, "dafce41f66cacaaa"),
    ("odd_diagonal_1_7", "proof", 3, "d052c966425fe847"),
    ("unit_diagonal_1_7", "proof", 44, "01e98d7a2b8e338c"),
    ("zero_weight_1_7", "proof", 3, "469eeb10efa36a4c"),
    ("cubic_trace_1_7", "proof", 2, "c67658786a9e5f6f"),
    ("kappa_three_1_7", "proof", 32, "fcaba578517918d0"),
    ("kappa_one_dimension_30", "proof", 32, "ce0ae85c7217708e"),
    ("table_1_7", "proof", 36, "2e4ae4ed3961f03c"),
    ("lower_ranks_1_7", "proof", 411, "64c43dac020207b5"),
    ("exact_value_14", "construction", 18, "1ae4cfab97440919"),
    ("tensor_construction_14", "construction", 18, "972305f1c517eeed"),
    ("tight_systems_1_7", "construction", 4, "db4d64cfee312a75"),
    ("infinite_family", "proof", 20, "dbfb3da94c28da2f"),
    ("other_angles", "proof", 176, "f4f0a918583fdf08"),
    ("prior_art_reductions", "prior art", 23, "d321d5d5c46fc50e"),
    ("baseline_1_5", "external control", 18, "54f45910c550d38e"),
    ("external_parameter_controls", "external control", 17, "06ff7fafe6bcb4fc"),
    ("two_distance_corollary", "proof", 18, "a1c45c68dd1bfc88"),
    ("linear_bound", "proof", 6, "9905c02966044a52"),
    ("sign_condition_witness", "construction", 365, "9abb770633724d18"),
    ("lemma_even_parity", "lemma", 3096, "42d2c0a07e2af38f"),
    ("lemma_odd_congruence", "lemma", 6216, "d4b041a66c4373e9"),
    ("constructed_controls", "construction", 21, "c8e6808f8eadd5d7"),
)
KINDS = ("source", "lemma", "proof", "construction", "external control", "prior art")

BOUNDARIES = {
    "proved here": "bounds in table_1_7 and other_angles, given the theorems of MANUSCRIPT.md; the systems of "
                   "36, 50, 64 and 120 lines and both systems of 18 lines, rebuilt entry by entry",
    "quoted, not proved": "KNOWN_5 (published values at angle 1/5); the parameters in EXTERNAL_SYSTEMS, "
                          "including the 344 lines in R^43; the unrestricted maxima of two-distance sets",
    "search cutoffs": "even defect <= %d, odd defect <= %d; beyond them the engine reports 'not excluded'"
                      % (MAX_DEFECT_EVEN, MAX_DEFECT_ODD)}


def manifest_problems():
    names = [row[0] for row in EXPECTED_CHECKS]
    if len(names) != EXPECTED_NUMBER or len(set(names)) != len(names):
        return "manifest has missing or repeated rows"
    if REGISTERED != names or list(CHECKS) != names:
        return "registered checks differ from the manifest"
    if any(row[1] not in KINDS for row in EXPECTED_CHECKS):
        return "unknown kind"
    return ""


def coverage_problems(name, log, expected):
    _, _, count, digest = expected
    if len(set(log.keys)) != len(log.keys):
        return "%s visited a case twice" % name
    if len(log.keys) != count:
        return "%s covered %d cases" % (name, len(log.keys))
    if log.digest() != digest:
        return "%s visited other cases than the pinned ones" % name
    return ""


def parse_arguments():
    parser = argparse.ArgumentParser(prog="verify_equiangular.py", allow_abbrev=False, add_help=False,
                                     description="exact verifier for MANUSCRIPT.md")
    parser.add_argument("--json", action="store_true", help="print a JSON report")
    parser.add_argument("--fail-fast", action="store_true", help="stop after the first failing check")
    parser.add_argument("-h", "--help", action="store_true", help="print this help and exit")
    args, unknown = parser.parse_known_args()
    if unknown:
        parser.print_usage(sys.stderr)
        sys.exit(2)
    if args.help:
        parser.print_help()
        sys.exit(0)
    return args


def main():
    options = parse_arguments()
    rows, failed = [], []
    executed_names = []
    expected = {row[0]: row for row in EXPECTED_CHECKS}
    problem = manifest_problems()
    if problem:
        failed.append("manifest_guard")
        rows.append(("manifest_guard", "source", "FAIL", problem))
    for name, fn in CHECKS.items():
        if failed and options.fail_fast:
            break
        kind = expected[name][1] if name in expected else "unlisted"
        log = Ledger()
        try:
            fn(log)
            problem = coverage_problems(name, log, expected[name]) if name in expected else "%s is unlisted" % name
        except CoverageError as error:
            problem = "%s: %s" % (name, error)
        except Exception as error:
            failed.append(name)
            rows.append((name, kind, "FAIL", "%s: %s" % (type(error).__name__, error)))
            continue
        executed_names.append(name)
        if problem:
            failed.append("manifest_guard")
            rows.append(("manifest_guard", kind, "FAIL", problem))
        else:
            rows.append((name, kind, "PASS", "cases=%d keys=%s" % (len(log.keys), log.digest())))
    expected_names = [row[0] for row in EXPECTED_CHECKS]
    if len(executed_names) != len(expected_names):
        failed.append("manifest_guard")
        rows.append(("manifest_guard", "source", "FAIL",
                     "executed %d of %d registered checks" % (len(executed_names), len(expected_names))))
    elif len(set(executed_names)) != len(executed_names):
        failed.append("manifest_guard")
        rows.append(("manifest_guard", "source", "FAIL", "a check was executed twice"))
    elif tuple(executed_names) != tuple(expected_names):
        failed.append("manifest_guard")
        rows.append(("manifest_guard", "source", "FAIL", "check execution order differs from the manifest"))
    verdict = "PASS" if not failed else "FAIL"
    if options.json:
        print(json.dumps({"verdict": verdict, "failed": failed, "checks": [list(r) for r in rows],
                          "executed": len(executed_names),
                          "boundaries": BOUNDARIES,
                          "table_1_7": {str(d): list(v) for d, v in TABLE_7.items()},
                          "other_angles": {str(a): {str(d): list(v) for d, v in t.items()} for a, t in OTHER.items()}},
                         indent=1, sort_keys=True))
    else:
        for name, kind, state, text in rows:
            print("%-4s %-28s %-17s %s" % (state, name, kind, text))
        for title, text in BOUNDARIES.items():
            print("NOTE %s: %s" % (title, text))
        print("VERDICT %s (%d checks)" % (verdict, len(executed_names)))
    return 0 if not failed else 1


EXPECTED_NUMBER = 29

if __name__ == "__main__":
    sys.exit(main())
