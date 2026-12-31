#!/usr/bin/env python3
"""Exact certificate verifier for the folded-seam three-term progression bound.

Proves, with integer and Fraction arithmetic only, that the fixed folded-seam
recursions with restricted intercept H = 17/60 accept a per-coordinate rate
rho in [0.5810382, 0.5810384], hence r_3(N) >= N 2^-(C+o(1)) sqrt(log_2 N)
with C = sqrt(8 log_2(10^7/5810382)) < 2.50326998790, and that the companion
recursion with H = 0.2821 accepts rho in [0.5810360, 0.5810363].

Every check raises RuntimeError("certificate failure") through check(); the
code uses no floating point anywhere, so the result is identical under -O.
Run with no arguments to verify, or with --emit-certificates PATH
to also write the exact rational certificate file.
"""

import json
import sys
from bisect import bisect_right
from fractions import Fraction as F
from functools import cache
from math import lcm
from pathlib import Path


def check(ok):
    if not ok:
        raise RuntimeError("certificate failure")


# Raw parameters, all exact decimals.
q, c, lo = F(1, 2), F(2, 3), F(-1, 2)
b, g, l, j = map(F, ('1.3', '-.204', '-.025', '.131'))
hs = [F(15 * i - 165, 10000) for i in range(21)]
ps = [(q + 2 * h) / b for h in hs]
p, top = ps[0], ps[-1]
A, B, J, D = -g / 6, q - b / 6, q / (b - g), q / b
L0, c0 = 1 - 2 * (B - A), 3 * q - 2 * B
x0 = c - 2 * (A + j) - L0
kap = c - x0 - c0
beta = (q - kap) / 2
bend = (L0 - q) / (2 * (b - g))
joint = F('.012')
m = lambda t: max(g * t / 2, min(b * t / 2 - q / 2, 0))
C = lambda t: min(q + b * t / 2, 3 * q / 2)
V = 10 ** 12
NGRID = 6000


def make_chart(H):
    """Seam chart for restricted intercept H; returns chart(t0)."""
    def chart(t0):
        delta = (lambda t: L0 - 2 * (b - g) * t - q) if t0 < bend else (lambda t: F(0))
        L = lambda t: L0 - 2 * (b - g) * t - delta(t)
        U = lambda t: (1 + L(t)) / 2
        cut = lambda t: 2 * (L0 - H + j) - delta(t)
        X = lambda t, u: x0 + 2 * b * t + delta(t) + u
        Y = lambda t, u: 2 * (c0 - 2 * b * t - delta(t) - u) - c / 2
        if t0 < joint:
            a = lambda t: F('-.335') - F('.45') * t
            e = lambda t: F('-.19') - F('1.7') * t
            k = F('1.63')
        else:
            a = lambda t: F('-.36') + F('2.8') * t
            e = lambda t: F('-.235') + F('1.6') * t
            k = F('1.74')
        D0 = lambda t, u: a(t) + k * u
        E = lambda t, u: e(t) + k * u
        Z = lambda t, u: -a(t) - e(t) - k * (2 * u - 1)
        return L, U, cut, X, Y, D0, E, Z
    return chart


def run_path(H, chart, ncoords, plan):
    """Replay one multi-coordinate path against the direct affine tail.

    Each row spec is a dict with a kind and phase data. Every row is validated
    against the selection rules (terminal window with one coordinate left,
    ordinary rows with two or three left, enlarged rows with at least four
    left and state at least p, forced rows after a low fold or a restricted
    high), and the compressed recursion (mul, add, mem) is checked against
    the direct per-coordinate affine tail after every update.
    """
    mul, add, mem = 1, 0, F(0)
    direct = [(1, F(0))] * ncoords
    state = F(1)
    force = None

    def read(target, k):
        a, d = direct[k]
        raw = ((target - d) / a) % 1
        check((a * raw + d) % 1 == target % 1)
        val = (mul * raw + add + beta * kap ** k * mem) % 1
        check(val == target % 1)
        return val

    def update(sig, parent, child=None):
        nonlocal mul, add, mem, direct
        off = q if sig < 0 else 0
        direct = [(sig * a, sig * d + off + beta * kap ** i * parent)
                  for i, (a, d) in enumerate(direct[1:])]
        if child is None:
            mem = sig * kap * mem + parent
        else:
            check(mem != 0 and beta * kap != 0)
            direct = [(a, d + beta * kap ** i * child)
                      for i, (a, d) in enumerate(direct[1:])]
            mem = sig * kap ** 2 * mem + kap * parent + child
        mul, add = sig * mul, sig * add + off
        for i, (a, d) in enumerate(direct):
            check(a == mul and d == add + beta * kap ** i * mem)

    def largest_h(st):
        cand = [hh for hh, pp in zip(hs, ps) if st >= pp]
        check(len(cand) > 0)
        return cand[-1]

    for si, spec in enumerate(plan):
        kind = spec['kind']
        n = len(direct)
        if kind == 'terminal':
            check(n == 1 and si == len(plan) - 1 and force is None)
            y = read(spec['phase'], 0)
            check(F('.08') < y < F('.12'))
            direct = direct[1:]
            continue
        check(n >= 2)
        if force is not None:
            if force[0] == 'ordinary':
                check(kind == 'ordinary')
                _, st, fl = force
                check(state == st)
                y = read(spec['phase'], 0)
                check(fl < y < min(C(st), fl + q))
                update(1, 2 * y - c / 2)
                state = 2 * y - c / 2
            else:
                check(kind == 'forced_low')
                _, flo, fhi = force
                y = read(spec['phase'], 0)
                check(flo < y < fhi)
                update(1, 2 * y - c / 2)
                state = 2 * y - c / 2
            force = None
            continue
        if n >= 4 and state >= p:
            h = largest_h(state)
            r = 2 * h - l
            if kind == 'seam':
                t, u, e = spec['t'], spec['u'], spec['e']
                check(l < t < r)
                L, U, cut, X, Y, D0, E, Z = chart(t)
                read(q + t, 0)
                T = (X(t, 0) + c / 2) / 2
                theta = T + u / 2 + F(e) / 2
                w = read(theta - beta * (c + 2 * t), 1)
                cr = (Y(t, 0) + c / 2) / 2
                z = (cr + 2 * w - q - beta * (c - 4 * t)) % 1
                sheet = (2 * (w + beta * (c + 2 * t)) - X(t, z) - c / 2) % 2
                check(z == u and sheet == e)
                check(0 < z < U(t))
                check(e == 0 or z < cut(t))
                if z < L(t):
                    Fv = min(X(t, z), D0(t, z))
                    Ev = E(t, z)
                    st = (Fv, Ev)[e]
                    fl = m(st) if Fv <= F('-.04') else max(m(Fv), m(Ev))
                    update(1, c + 2 * t, X(t, z))
                    state = st
                    force = ('ordinary', st, fl)
                else:
                    check(z > L(t))
                    st = min(Y(t, z), Z(t, z))
                    update(-2, c - 4 * t, Y(t, z))
                    state = st
                continue
            check(kind == 'enlarged')
            y = read(spec['phase'], 0)
            if l < y < q + l:
                update(1, 2 * y - c / 2)
                state = 2 * y - c / 2
            elif q + r < y < 3 * q / 2 + l:
                update(-2, 4 * c - 4 * y)
                state = 4 * c - 4 * y
            elif 3 * q / 2 + l < y < 3 * q / 2 + h:
                yy = y - 3 * q / 2
                update(-2, 4 * c - 4 * y)
                state = 4 * c - 4 * y
                force = ('direct_low', j - 2 * g * yy, H - 2 * b * yy)
            else:
                check(False)
            continue
        check(kind == 'ordinary')
        y = read(spec['phase'], 0)
        fl = m(state)
        check(fl < y < min(C(state), fl + q))
        if y < fl + q:
            update(1, 2 * y - c / 2)
            state = 2 * y - c / 2
        else:
            update(-2, 4 * c - 4 * y)
            state = 4 * c - 4 * y
    check(len(direct) == 0)


def carry_triple(p1, p2, p3):
    """One admitted phase triple with defect exactly -1 at state p = 1.

    All three phases lie inside the ordinary row interval (m(1), C(1)), the
    defect q1 + q3 - 2 q2 is exactly -1, the phases form an arithmetic
    progression modulo one, the pattern about the floor is low, high, low,
    and the state sum after those actions is twice the defect plus two.
    """
    check(m(1) < p1 < C(1) and m(1) < p2 < C(1) and m(1) < p3 < C(1))
    check(p1 + p3 - 2 * p2 == -1)
    check((p1 + p3) % 1 == (2 * p2) % 1)
    check(p1 < m(1) + q and p3 < m(1) + q and p2 > m(1) + q)
    check(p1 + p3 < F(1, 2))
    zsum = (2 * p1 - c / 2) + (4 * c - 4 * p2) + (2 * p3 - c / 2)
    check(zsum == 2 * (p1 + p3 - 2 * p2) + 2)
    check(zsum == 0)
    return zsum


def logbounds(x):
    """Lower and upper rational bounds for log(x) via the atanh series."""
    z = (x - 1) / (x + 1)
    a = sum(2 * z ** i / i for i in range(1, 40, 2))
    return a, a + 2 * z ** 41 / (41 * (1 - z * z))


def certify(t, d):
    """Certify d/10^11 < C(t) < (d+1)/10^11 with C(t) = sqrt(8 log_2(1/t))."""
    a, b0 = logbounds(1 / t)
    u, z = logbounds(F(2))
    check(d * d * z < 8 * a * 10 ** 22 and 8 * b0 * 10 ** 22 < (d + 1) ** 2 * u)
    return d
PATH_TABLE_0 = [
    (5, [{'kind': 'enlarged', 'phase': F('2/5')}, {'kind': 'seam', 't': F('-1/50'), 'u': F('1/10'), 'e': 0}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (5, [{'kind': 'enlarged', 'phase': F('2/5')}, {'kind': 'seam', 't': F('-1/50'), 'u': F('1/10'), 'e': 1}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (5, [{'kind': 'enlarged', 'phase': F('2/5')}, {'kind': 'seam', 't': F('-1/50'), 'u': F('11/20'), 'e': 0}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (5, [{'kind': 'enlarged', 'phase': F('2/5')}, {'kind': 'seam', 't': F('-1/50'), 'u': F('11/20'), 'e': 1}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (5, [{'kind': 'enlarged', 'phase': F('14/25')}, {'kind': 'seam', 't': F('1/50'), 'u': F('1/10'), 'e': 0}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (5, [{'kind': 'enlarged', 'phase': F('14/25')}, {'kind': 'seam', 't': F('1/50'), 'u': F('1/10'), 'e': 1}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (5, [{'kind': 'enlarged', 'phase': F('14/25')}, {'kind': 'seam', 't': F('1/50'), 'u': F('11/20'), 'e': 0}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (5, [{'kind': 'enlarged', 'phase': F('14/25')}, {'kind': 'seam', 't': F('1/50'), 'u': F('11/20'), 'e': 1}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (7, [{'kind': 'enlarged', 'phase': F('2/5')}, {'kind': 'seam', 't': F('1/200'), 'u': F('1/2'), 'e': 0}, {'kind': 'seam', 't': F('-1/50'), 'u': F('1/10'), 'e': 0}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (7, [{'kind': 'enlarged', 'phase': F('14/25')}, {'kind': 'seam', 't': F('1/200'), 'u': F('1/2'), 'e': 0}, {'kind': 'seam', 't': F('-1/50'), 'u': F('1/10'), 'e': 1}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (7, [{'kind': 'enlarged', 'phase': F('2/5')}, {'kind': 'seam', 't': F('1/200'), 'u': F('1/2'), 'e': 0}, {'kind': 'seam', 't': F('-1/50'), 'u': F('11/20'), 'e': 0}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (7, [{'kind': 'enlarged', 'phase': F('14/25')}, {'kind': 'seam', 't': F('1/200'), 'u': F('1/2'), 'e': 0}, {'kind': 'seam', 't': F('-1/50'), 'u': F('11/20'), 'e': 1}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (7, [{'kind': 'enlarged', 'phase': F('2/5')}, {'kind': 'seam', 't': F('1/200'), 'u': F('1/2'), 'e': 1}, {'kind': 'seam', 't': F('-1/50'), 'u': F('1/10'), 'e': 0}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (7, [{'kind': 'enlarged', 'phase': F('14/25')}, {'kind': 'seam', 't': F('1/200'), 'u': F('1/2'), 'e': 1}, {'kind': 'seam', 't': F('-1/50'), 'u': F('1/10'), 'e': 1}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (7, [{'kind': 'enlarged', 'phase': F('2/5')}, {'kind': 'seam', 't': F('1/200'), 'u': F('1/2'), 'e': 1}, {'kind': 'seam', 't': F('-1/50'), 'u': F('11/20'), 'e': 0}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (7, [{'kind': 'enlarged', 'phase': F('14/25')}, {'kind': 'seam', 't': F('1/200'), 'u': F('1/2'), 'e': 1}, {'kind': 'seam', 't': F('-1/50'), 'u': F('11/20'), 'e': 1}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (7, [{'kind': 'enlarged', 'phase': F('2/5')}, {'kind': 'seam', 't': F('1/50'), 'u': F('9/20'), 'e': 0}, {'kind': 'seam', 't': F('-1/50'), 'u': F('1/10'), 'e': 0}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (7, [{'kind': 'enlarged', 'phase': F('14/25')}, {'kind': 'seam', 't': F('1/50'), 'u': F('9/20'), 'e': 0}, {'kind': 'seam', 't': F('-1/50'), 'u': F('1/10'), 'e': 1}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (7, [{'kind': 'enlarged', 'phase': F('2/5')}, {'kind': 'seam', 't': F('1/50'), 'u': F('9/20'), 'e': 0}, {'kind': 'seam', 't': F('-1/50'), 'u': F('11/20'), 'e': 0}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (7, [{'kind': 'enlarged', 'phase': F('14/25')}, {'kind': 'seam', 't': F('1/50'), 'u': F('9/20'), 'e': 0}, {'kind': 'seam', 't': F('-1/50'), 'u': F('11/20'), 'e': 1}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (7, [{'kind': 'enlarged', 'phase': F('2/5')}, {'kind': 'seam', 't': F('1/50'), 'u': F('9/20'), 'e': 1}, {'kind': 'seam', 't': F('-1/50'), 'u': F('1/10'), 'e': 0}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (7, [{'kind': 'enlarged', 'phase': F('14/25')}, {'kind': 'seam', 't': F('1/50'), 'u': F('9/20'), 'e': 1}, {'kind': 'seam', 't': F('-1/50'), 'u': F('1/10'), 'e': 1}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (7, [{'kind': 'enlarged', 'phase': F('2/5')}, {'kind': 'seam', 't': F('1/50'), 'u': F('9/20'), 'e': 1}, {'kind': 'seam', 't': F('-1/50'), 'u': F('11/20'), 'e': 0}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (7, [{'kind': 'enlarged', 'phase': F('14/25')}, {'kind': 'seam', 't': F('1/50'), 'u': F('9/20'), 'e': 1}, {'kind': 'seam', 't': F('-1/50'), 'u': F('11/20'), 'e': 1}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (8, [{'kind': 'enlarged', 'phase': F('2/5')}, {'kind': 'seam', 't': F('-1/50'), 'u': F('1/10'), 'e': 0}, {'kind': 'ordinary', 'phase': F('43359/125000')}, {'kind': 'seam', 't': F('-1/50'), 'u': F('1/10'), 'e': 0}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (8, [{'kind': 'enlarged', 'phase': F('14/25')}, {'kind': 'seam', 't': F('-1/50'), 'u': F('1/10'), 'e': 0}, {'kind': 'ordinary', 'phase': F('43359/125000')}, {'kind': 'seam', 't': F('-1/50'), 'u': F('1/10'), 'e': 1}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (8, [{'kind': 'enlarged', 'phase': F('2/5')}, {'kind': 'seam', 't': F('-1/50'), 'u': F('1/10'), 'e': 1}, {'kind': 'ordinary', 'phase': F('187143/500000')}, {'kind': 'seam', 't': F('-1/50'), 'u': F('1/10'), 'e': 0}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (8, [{'kind': 'enlarged', 'phase': F('14/25')}, {'kind': 'seam', 't': F('-1/50'), 'u': F('1/10'), 'e': 1}, {'kind': 'ordinary', 'phase': F('187143/500000')}, {'kind': 'seam', 't': F('-1/50'), 'u': F('1/10'), 'e': 1}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (8, [{'kind': 'enlarged', 'phase': F('2/5')}, {'kind': 'seam', 't': F('1/50'), 'u': F('1/10'), 'e': 0}, {'kind': 'ordinary', 'phase': F('18261/50000')}, {'kind': 'seam', 't': F('-1/50'), 'u': F('1/10'), 'e': 0}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (8, [{'kind': 'enlarged', 'phase': F('14/25')}, {'kind': 'seam', 't': F('1/50'), 'u': F('1/10'), 'e': 0}, {'kind': 'ordinary', 'phase': F('18261/50000')}, {'kind': 'seam', 't': F('-1/50'), 'u': F('1/10'), 'e': 1}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (8, [{'kind': 'enlarged', 'phase': F('2/5')}, {'kind': 'seam', 't': F('1/50'), 'u': F('1/10'), 'e': 1}, {'kind': 'ordinary', 'phase': F('180801/500000')}, {'kind': 'seam', 't': F('-1/50'), 'u': F('1/10'), 'e': 0}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (8, [{'kind': 'enlarged', 'phase': F('14/25')}, {'kind': 'seam', 't': F('1/50'), 'u': F('1/10'), 'e': 1}, {'kind': 'ordinary', 'phase': F('180801/500000')}, {'kind': 'seam', 't': F('-1/50'), 'u': F('1/10'), 'e': 1}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (7, [{'kind': 'enlarged', 'phase': F('73/100')}, {'kind': 'forced_low', 'phase': F('71983/500000')}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'ordinary', 'phase': F('1/5')}, {'kind': 'ordinary', 'phase': F('3/10')}, {'kind': 'ordinary', 'phase': F('2/5')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (7, [{'kind': 'enlarged', 'phase': F('3/4')}, {'kind': 'forced_low', 'phase': F('14611/100000')}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'ordinary', 'phase': F('1/5')}, {'kind': 'ordinary', 'phase': F('3/10')}, {'kind': 'ordinary', 'phase': F('2/5')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (7, [{'kind': 'enlarged', 'phase': F('7251/10000')}, {'kind': 'forced_low', 'phase': F('8440693/24375000')}, {'kind': 'seam', 't': F('-3/125'), 'u': F('1/10'), 'e': 0}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (7, [{'kind': 'enlarged', 'phase': F('7251/10000')}, {'kind': 'forced_low', 'phase': F('8440693/24375000')}, {'kind': 'seam', 't': F('-3/125'), 'u': F('1/10'), 'e': 1}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (7, [{'kind': 'enlarged', 'phase': F('7251/10000')}, {'kind': 'forced_low', 'phase': F('8440693/24375000')}, {'kind': 'seam', 't': F('-3/125'), 'u': F('11/20'), 'e': 0}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (7, [{'kind': 'enlarged', 'phase': F('7251/10000')}, {'kind': 'forced_low', 'phase': F('8440693/24375000')}, {'kind': 'seam', 't': F('-3/125'), 'u': F('11/20'), 'e': 1}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
]

PATH_TABLE_1 = [
    (5, [{'kind': 'enlarged', 'phase': F('2/5')}, {'kind': 'seam', 't': F('-1/50'), 'u': F('1/10'), 'e': 0}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (5, [{'kind': 'enlarged', 'phase': F('2/5')}, {'kind': 'seam', 't': F('-1/50'), 'u': F('1/10'), 'e': 1}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (5, [{'kind': 'enlarged', 'phase': F('2/5')}, {'kind': 'seam', 't': F('-1/50'), 'u': F('11/20'), 'e': 0}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (5, [{'kind': 'enlarged', 'phase': F('2/5')}, {'kind': 'seam', 't': F('-1/50'), 'u': F('11/20'), 'e': 1}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (5, [{'kind': 'enlarged', 'phase': F('14/25')}, {'kind': 'seam', 't': F('1/50'), 'u': F('1/10'), 'e': 0}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (5, [{'kind': 'enlarged', 'phase': F('14/25')}, {'kind': 'seam', 't': F('1/50'), 'u': F('1/10'), 'e': 1}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (5, [{'kind': 'enlarged', 'phase': F('14/25')}, {'kind': 'seam', 't': F('1/50'), 'u': F('11/20'), 'e': 0}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (5, [{'kind': 'enlarged', 'phase': F('14/25')}, {'kind': 'seam', 't': F('1/50'), 'u': F('11/20'), 'e': 1}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (7, [{'kind': 'enlarged', 'phase': F('2/5')}, {'kind': 'seam', 't': F('1/200'), 'u': F('1/2'), 'e': 0}, {'kind': 'seam', 't': F('-1/50'), 'u': F('1/10'), 'e': 0}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (7, [{'kind': 'enlarged', 'phase': F('14/25')}, {'kind': 'seam', 't': F('1/200'), 'u': F('1/2'), 'e': 0}, {'kind': 'seam', 't': F('-1/50'), 'u': F('1/10'), 'e': 1}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (7, [{'kind': 'enlarged', 'phase': F('2/5')}, {'kind': 'seam', 't': F('1/200'), 'u': F('1/2'), 'e': 0}, {'kind': 'seam', 't': F('-1/50'), 'u': F('11/20'), 'e': 0}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (7, [{'kind': 'enlarged', 'phase': F('14/25')}, {'kind': 'seam', 't': F('1/200'), 'u': F('1/2'), 'e': 0}, {'kind': 'seam', 't': F('-1/50'), 'u': F('11/20'), 'e': 1}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (7, [{'kind': 'enlarged', 'phase': F('2/5')}, {'kind': 'seam', 't': F('1/200'), 'u': F('1/2'), 'e': 1}, {'kind': 'seam', 't': F('-1/50'), 'u': F('1/10'), 'e': 0}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (7, [{'kind': 'enlarged', 'phase': F('14/25')}, {'kind': 'seam', 't': F('1/200'), 'u': F('1/2'), 'e': 1}, {'kind': 'seam', 't': F('-1/50'), 'u': F('1/10'), 'e': 1}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (7, [{'kind': 'enlarged', 'phase': F('2/5')}, {'kind': 'seam', 't': F('1/200'), 'u': F('1/2'), 'e': 1}, {'kind': 'seam', 't': F('-1/50'), 'u': F('11/20'), 'e': 0}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (7, [{'kind': 'enlarged', 'phase': F('14/25')}, {'kind': 'seam', 't': F('1/200'), 'u': F('1/2'), 'e': 1}, {'kind': 'seam', 't': F('-1/50'), 'u': F('11/20'), 'e': 1}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (7, [{'kind': 'enlarged', 'phase': F('2/5')}, {'kind': 'seam', 't': F('1/50'), 'u': F('9/20'), 'e': 0}, {'kind': 'seam', 't': F('-1/50'), 'u': F('1/10'), 'e': 0}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (7, [{'kind': 'enlarged', 'phase': F('14/25')}, {'kind': 'seam', 't': F('1/50'), 'u': F('9/20'), 'e': 0}, {'kind': 'seam', 't': F('-1/50'), 'u': F('1/10'), 'e': 1}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (7, [{'kind': 'enlarged', 'phase': F('2/5')}, {'kind': 'seam', 't': F('1/50'), 'u': F('9/20'), 'e': 0}, {'kind': 'seam', 't': F('-1/50'), 'u': F('11/20'), 'e': 0}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (7, [{'kind': 'enlarged', 'phase': F('14/25')}, {'kind': 'seam', 't': F('1/50'), 'u': F('9/20'), 'e': 0}, {'kind': 'seam', 't': F('-1/50'), 'u': F('11/20'), 'e': 1}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (7, [{'kind': 'enlarged', 'phase': F('2/5')}, {'kind': 'seam', 't': F('1/50'), 'u': F('9/20'), 'e': 1}, {'kind': 'seam', 't': F('-1/50'), 'u': F('1/10'), 'e': 0}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (7, [{'kind': 'enlarged', 'phase': F('14/25')}, {'kind': 'seam', 't': F('1/50'), 'u': F('9/20'), 'e': 1}, {'kind': 'seam', 't': F('-1/50'), 'u': F('1/10'), 'e': 1}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (7, [{'kind': 'enlarged', 'phase': F('2/5')}, {'kind': 'seam', 't': F('1/50'), 'u': F('9/20'), 'e': 1}, {'kind': 'seam', 't': F('-1/50'), 'u': F('11/20'), 'e': 0}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (7, [{'kind': 'enlarged', 'phase': F('14/25')}, {'kind': 'seam', 't': F('1/50'), 'u': F('9/20'), 'e': 1}, {'kind': 'seam', 't': F('-1/50'), 'u': F('11/20'), 'e': 1}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (8, [{'kind': 'enlarged', 'phase': F('2/5')}, {'kind': 'seam', 't': F('-1/50'), 'u': F('1/10'), 'e': 0}, {'kind': 'ordinary', 'phase': F('43359/125000')}, {'kind': 'seam', 't': F('-1/50'), 'u': F('1/10'), 'e': 0}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (8, [{'kind': 'enlarged', 'phase': F('14/25')}, {'kind': 'seam', 't': F('-1/50'), 'u': F('1/10'), 'e': 0}, {'kind': 'ordinary', 'phase': F('43359/125000')}, {'kind': 'seam', 't': F('-1/50'), 'u': F('1/10'), 'e': 1}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (8, [{'kind': 'enlarged', 'phase': F('2/5')}, {'kind': 'seam', 't': F('-1/50'), 'u': F('1/10'), 'e': 1}, {'kind': 'ordinary', 'phase': F('187143/500000')}, {'kind': 'seam', 't': F('-1/50'), 'u': F('1/10'), 'e': 0}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (8, [{'kind': 'enlarged', 'phase': F('14/25')}, {'kind': 'seam', 't': F('-1/50'), 'u': F('1/10'), 'e': 1}, {'kind': 'ordinary', 'phase': F('187143/500000')}, {'kind': 'seam', 't': F('-1/50'), 'u': F('1/10'), 'e': 1}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (8, [{'kind': 'enlarged', 'phase': F('2/5')}, {'kind': 'seam', 't': F('1/50'), 'u': F('1/10'), 'e': 0}, {'kind': 'ordinary', 'phase': F('18261/50000')}, {'kind': 'seam', 't': F('-1/50'), 'u': F('1/10'), 'e': 0}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (8, [{'kind': 'enlarged', 'phase': F('14/25')}, {'kind': 'seam', 't': F('1/50'), 'u': F('1/10'), 'e': 0}, {'kind': 'ordinary', 'phase': F('18261/50000')}, {'kind': 'seam', 't': F('-1/50'), 'u': F('1/10'), 'e': 1}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (8, [{'kind': 'enlarged', 'phase': F('2/5')}, {'kind': 'seam', 't': F('1/50'), 'u': F('1/10'), 'e': 1}, {'kind': 'ordinary', 'phase': F('180801/500000')}, {'kind': 'seam', 't': F('-1/50'), 'u': F('1/10'), 'e': 0}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (8, [{'kind': 'enlarged', 'phase': F('14/25')}, {'kind': 'seam', 't': F('1/50'), 'u': F('1/10'), 'e': 1}, {'kind': 'ordinary', 'phase': F('180801/500000')}, {'kind': 'seam', 't': F('-1/50'), 'u': F('1/10'), 'e': 1}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (7, [{'kind': 'enlarged', 'phase': F('73/100')}, {'kind': 'forced_low', 'phase': F('108067/750000')}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'ordinary', 'phase': F('1/5')}, {'kind': 'ordinary', 'phase': F('3/10')}, {'kind': 'ordinary', 'phase': F('2/5')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (7, [{'kind': 'enlarged', 'phase': F('3/4')}, {'kind': 'forced_low', 'phase': F('4387/30000')}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'ordinary', 'phase': F('1/5')}, {'kind': 'ordinary', 'phase': F('3/10')}, {'kind': 'ordinary', 'phase': F('2/5')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (7, [{'kind': 'enlarged', 'phase': F('7251/10000')}, {'kind': 'forced_low', 'phase': F('45017831/130000000')}, {'kind': 'seam', 't': F('-3/125'), 'u': F('1/10'), 'e': 0}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (7, [{'kind': 'enlarged', 'phase': F('7251/10000')}, {'kind': 'forced_low', 'phase': F('45017831/130000000')}, {'kind': 'seam', 't': F('-3/125'), 'u': F('1/10'), 'e': 1}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (7, [{'kind': 'enlarged', 'phase': F('7251/10000')}, {'kind': 'forced_low', 'phase': F('45017831/130000000')}, {'kind': 'seam', 't': F('-3/125'), 'u': F('11/20'), 'e': 0}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
    (7, [{'kind': 'enlarged', 'phase': F('7251/10000')}, {'kind': 'forced_low', 'phase': F('45017831/130000000')}, {'kind': 'seam', 't': F('-3/125'), 'u': F('11/20'), 'e': 1}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'ordinary', 'phase': F('1/10')}, {'kind': 'terminal', 'phase': F('1/10')}]),
]

HEIGHTS_0 = [993936202320, 994396169833, 994859777904, 995325802017, 995781310090,
             996218626039, 996636020621, 997032889175, 997411752851, 997770606831,
             998108734616, 998425256321, 998719229469, 998989672110, 999235403665,
             999450493599, 999631736350, 999778245588, 999889099137, 999963343576,
             1000000000000]
HEIGHTS_1 = [993911445166, 994370307438, 994833079511, 995298529478, 995753479245,
             996190126844, 996606741707, 997002955108, 997381694273, 997740560578,
             998078836522, 998395641170, 998690030898, 998961022385, 999207593234,
             999427063350, 999613077320, 999764316168, 999879856713, 999958744585,
             1000000000000]


def main(argv):
    emit_path = None
    args = argv[1:]
    if args[:1] == ['--emit-certificates']:
        if len(args) != 2:
            sys.stderr.write('usage: verify_folded_seam_250327.py '
                             '[--emit-certificates PATH]\n')
            return 2
        emit_path = args[1]
    elif args:
        sys.stderr.write('usage: verify_folded_seam_250327.py '
                         '[--emit-certificates PATH]\n')
        return 2

    cert_variants = []
    H = F('0.2821')
    low, high = F(581036, 10 ** 6), F(5810363, 10 ** 7)
    rate = (low + high) / 2
    heights = HEIGHTS_0
    for variant in (0, 1):
        if variant:
            H = B
            low, high = F(5810382, 10 ** 7), F(5810384, 10 ** 7)
            rate = F('.581038255')
            heights = HEIGHTS_1
        chart = make_chart(H)
        x = sorted({F(i, NGRID) for i in range(-NGRID // 2, int(p * NGRID) + 1)}
                   | {J, p} | {(z - c) / b for z in ps} | {(c - z) / (2 * b) for z in ps})
        nodes = x + ps[1:] + [F(1)]

        # Range and identity checks for signed, ordinary and enlarged rows.
        width = F(1, 10)
        for t in (lo, 0, J, D, F(1)):
            check(g * t / 2 <= m(t) <= m(lo) and C(t) <= min(q + b * t / 2, m(t) + 3 * q / 2))
            check(C(t) - m(lo) > width and m(t) >= m(J) > -F(1, 8))
            check(min(c + 2 * m(t), c - 4 * m(t)) > top)
            check(lo <= 2 * m(t) - c / 2 and max(c + 2 * m(t), c - 4 * m(t)) <= 1)
        check(2 * m(lo) - c / 2 < 0 and lo <= -c / 2 and q + b * lo / 2 > 0)
        check(g < 0 < b and l > -F(1, 8) and C(lo) - m(lo) == F('.124'))
        check(l < bend < joint < 2 * hs[-1] - l and B == F(17, 60))
        check(all(i < k for i, k in zip(ps, ps[1:])))
        for h, t in zip(hs, ps):
            r = 2 * h - l
            check(width < 3 * q / 2 + h - l and c + 2 * l > lo and -c / 2 - 4 * l <= 1)
            for s0 in (l, 2 * r - l):
                check(lo < 2 * s0 - c / 2 < 0 and A + g * s0 < B + b * s0 < q)
                check(m(2 * s0 - c / 2) == A + g * s0 and C(2 * s0 - c / 2) == B + b * s0)
            check(g * t / 2 <= l and q + b * t / 2 == 3 * q / 2 + h and l < h)
            check(l < q + l < q + r < 3 * q / 2 + l < 3 * q / 2 + h < 1 + l)
            check(lo <= 2 * l - c / 2 and lo <= -c / 2 - 4 * h < c - 4 * r <= 1 and c + 2 * l <= 1)
            check(2 * r - l < F(1, 6) < q + l and 2 * (3 * q / 2 + l) - 1 - l == q + l)
            check(2 * (3 * q / 2 + h) - 1 - l == q + r and 2 * (q + l) > q + 2 * h)
            for y in (l, h):
                check(lo <= -c / 2 - 4 * y < 0
                      and A - 2 * g * y < j - 2 * g * y < H - 2 * b * y <= B - 2 * b * y < q)
                check(H - j - 2 * (b - g) * y > width)
                check(lo < 2 * (j - 2 * g * y) - c / 2 < 2 * (H - 2 * b * y) - c / 2 < 1)
        check(0 < F('.08') < F('.12') and 3 * F('.12') < q and 2 * F('.04') < 1)

        # Multi-coordinate path replay against the direct affine tail.
        table = PATH_TABLE_1 if variant else PATH_TABLE_0
        for ncoords, plan in table:
            run_path(H, chart, ncoords, plan)

        # Spectral witnesses: propose ordinates, then check everything exactly.
        def propose():
            a = [c + b * t if t < 0 else c - 2 * b * t for t in x]
            d = [2 * m(t) - c / 2 for t in x]
            scale = lcm(*(t.denominator for t in nodes + a + d))
            X, Y, Z = [[int(scale * t) for t in row] for row in (nodes, a, d)]

            def integ(t):
                i = bisect_right(X, t) - 1
                u = t - X[i]
                return S[i] + 2 * u * v[i] + u * u * (w[i] - v[i]) // (X[i + 1] - X[i])
            v = [V] * len(x)
            for _ in range(145):
                w = v[1:] + heights
                v = v[:-1] + heights
                S = [0]
                for i in range(len(v)):
                    S.append(S[-1] + (X[i + 1] - X[i]) * (v[i] + w[i]))
                z = 3 * integ(int(scale * c))
                v = [((2 * integ(y) if t < 0 else z - integ(y)) - 2 * integ(d0))
                     * rate.denominator // (8 * scale * rate.numerator)
                     for t, y, d0 in zip(x, Y, Z)]
            return [F(t, V) for t in v]

        v = propose()
        left = v[:-1] + [F(t, V) for t in heights]
        right = v[1:] + left[len(x) - 1:]

        def advance(I, h, a, d):
            f, G, K = I
            return (f + h * (a + d) / 2, G + h * f + h * h * (2 * a + d) / 6,
                    K + h * G + h * h * f / 2 + h ** 3 * (3 * a + d) / 24)
        S = [(0, 0, 0)]
        for u, z, a, d in zip(nodes, nodes[1:], left, right):
            S.append(advance(S[-1], z - u, a, d))

        @cache
        def P(t):
            check(lo <= t <= 1)
            i = min(len(left) - 1, bisect_right(nodes, t) - 1)
            h = t - nodes[i]
            return advance(S[i], h, left[i],
                           left[i] + h * (right[i] - left[i]) / (nodes[i + 1] - nodes[i]))

        def R(t):
            return P(c + b * t)[0] / 2 if t < 0 else (3 * P(c)[0] - P(max(-c / 2, c - 2 * b * t))[0]) / 4

        def W(t):
            return P(2 * m(t) - c / 2)[0] / 2

        check(lo == x[0] and x[-1] == p and 0 < J < p < D < top < 1)
        check(len(left) == len(right) == len(nodes) - 1 and 0 < v[0] and right[-1] == 1)
        for t, z, w, y in zip(nodes, nodes[1:], left, right):
            check(t < z and 0 <= y - w <= F(6, 5) * (z - t))
        check(all(a <= d for a, d in zip(right, left[1:])))
        check(0 in x and J in x and all(z in x for t in ps for z in ((t - c) / b, (c - t) / (2 * b))))
        for n in (1, 2, 3):
            check(F('.04') * width ** (n - 1) >= low ** n / 5000 and 1 <= 100 * high ** n * v[0])
        slack = []
        for t, y in zip(x, v):
            val = R(t) - W(t)
            slack.append(min(val - low * y, high * y - val))
        ordinary = min(min(slack[i:i + 2]) - F(6, 5) * (b * b + g * g if t < 0 else 3 * b * b)
                       * (z - t) ** 2 / 16
                       for i, (t, z) in enumerate(zip(x, x[1:])))
        check(ordinary > 0)

        @cache
        def prim(kind, t):
            check(lo <= t <= 1)
            if kind == 'P':
                return P(t)[:2]
            rows = ([(lo, 0, 0, q, b, c), (0, D, 3 * P(c)[0] / 4, -q / 2, -2 * b, c), (D, 1, R(D), 0, 1, 0)]
                    if kind == 'R' else
                    [(lo, J, 0, q, g, -c / 2), (J, D, 0, q, b, -F(5, 6)), (D, 1, W(D), 0, 1, 0)])
            I = G = F(0)
            for u, z, f, h, s, y in rows:
                if t <= u:
                    break
                e = min(z, t) - u
                G += I * e + f * e * e / 2
                I += f * e
                if h:
                    a, d = P(s * u + y), P(s * (u + e) + y)
                    G += h * ((d[2] - a[2]) / s ** 2 - e * a[1] / s)
                    I += h * (d[1] - a[1]) / s
            return I, G

        def edges(poly):
            return zip(poly, poly[1:] + poly[:1])

        def clip(poly, f):
            out = []
            for a, d in edges(poly):
                u, z = f(*a), f(*d)
                if u >= 0:
                    out.append(a)
                if u * z < 0:
                    out.append(tuple(i + (k - i) * u / (u - z) for i, k in zip(a, d)))
            return out

        def split(poly, f):
            return clip(poly, f), clip(poly, lambda t, u: -f(t, u))

        def area(poly, kind, f):
            total = 0
            slope = f(0, 1) - f(0, 0)
            for a, d in edges(poly):
                u, z = f(*a), f(*d)
                I, G = prim(kind, u)
                total += (a[0] - d[0]) * (I if u == z else (prim(kind, z)[1] - G) / (z - u))

            def dd(u, z):
                I, G = prim(kind, u)
                return I if u == z else (prim(kind, z)[1] - G) / (z - u)
            tri = 0
            for a, d in zip(poly[1:], poly[2:]):
                o = poly[0]
                det = (a[0] - o[0]) * (d[1] - o[1]) - (a[1] - o[1]) * (d[0] - o[0])
                check(det >= 0)
                if det:
                    i, j0, k = sorted(f(*t) for t in (o, a, d))
                    tri += det * (dd(j0, k) - dd(i, j0)) / (k - i)
            check(total / slope == tri and tri >= 0)
            return total / slope

        def fold(t0, t1):
            L, U, cut, X, Y, D0, E, Z = chart(t0)
            bot = [(t0, 0), (t1, 0), (t1, L(t1)), (t0, L(t0))]
            up = [(t0, L(t0)), (t1, L(t1)), (t1, U(t1)), (t0, U(t0))]
            for t in (t0, t1):
                d = L0 - 2 * (b - g) * t - L(t)
                cr, T = c0 - 2 * b * t - d, (X(t, 0) + c / 2) / 2
                check(d >= 0 and 0 < L(t) <= q < cut(t) and L(t) == 2 * U(t) - 1 <= q)
                check(cr - q + 2 * (A + g * t) == L(t) and cr - q + 2 * (B + b * t) <= 1)
                check(2 * T == q + 2 * beta - cr and 0 < T < T + U(t) / 2 < F('.65'))
                check(-F('.15') < q - B - H + b * t < q - A - j + g * t < F('.4'))
                check(T + L(t) / 2 == q - A - j + g * t and T + cut(t) / 2 - q == q - B - H + b * t)
                check(2 * X(t, 0) + Y(t, q) == -2 * kap and D0(t, 0) + E(t, 0) + Z(t, q) == 0)
            for t, u in bot:
                check(lo <= D0(t, u) < E(t, u) <= 1 and lo <= X(t, u) <= 1)
            for t, u in up:
                check(lo <= Y(t, u) <= 1 and lo <= Z(t, u) <= 1)
            s = area(bot, 'R', E)
            for poly, F0 in zip(split(bot, lambda t, u: X(t, u) - D0(t, u)), (D0, X)):
                s += area(poly, 'R', F0)
                separate, common = split(poly, lambda t, u: -F0(t, u) - F('.04'))
                for t, u in separate:
                    check(b * F0(t, u) <= g * E(t, u) and E(t, u) < J)
                for t, u in clip(poly, lambda t, u: E(t, u) - D):
                    check(F0(t, u) >= 0)
                s -= area(separate, 'W', F0) + area(separate, 'W', E)
                below, above = split(common, lambda t, u: D - E(t, u))
                u0, u1 = split(below, lambda t, u: g * F0(t, u) - b * E(t, u) + q)
                s -= 2 * (area(u0, 'W', F0) + area(u1, 'W', E) + area(above, 'W', E))
            z = 0
            for poly, f in zip(split(up, lambda t, u: Y(t, u) - Z(t, u)), (Z, Y)):
                z += area(poly, 'P', f) + area(clip(poly, lambda t, u: cut(t) - u), 'P', f)
            return s, z

        def rest(h, t, s):
            a, d = 2 * t - 4 * s * l - c / 2, 2 * t - 4 * s * h - c / 2
            return (h - l) * (P(d)[1] - P(a)[1]) / (2 * (d - a))

        def enlarged():
            t0, s, z = l, 0, 0
            for h in hs:
                r = 2 * h - l
                for t1 in [t for t in (bend, joint, r) if t0 < t <= r]:
                    ds, dz = fold(t0, t1)
                    s, z, t0 = s + ds, z + dz, t1
                check(t0 == r)
                a = (P(c + 2 * l)[0] - P(2 * l - c / 2)[0]) / 2 \
                    + (P(c - 4 * r)[0] - P(-c / 2 - 4 * l)[0]) / 4
                yield a, rest(h, H, b) - rest(h, j, g), z / 2, s / 2

        gaps = []
        levels_data = []
        for (a, rd, z2, s2), y, h in zip(enlarged(), heights, hs):
            d = rd + z2
            f = s2
            check(min(a, d, f) > 0)
            gl = a + d / low + f / low ** 2 - low * y / V
            gh = high * y / V - a - d / high - f / high ** 2
            gaps.extend([gl, gh])
            levels_data.append({'h': h, 'A1': a, 'rest_diff': rd, 'fold_upper': z2,
                                'A2': d, 'fold_lower': s2, 'A3': f,
                                'witness': F(y, V), 'gap_low': gl, 'gap_high': gh})
        check(len(gaps) == 2 * len(hs) and min(gaps) > 0)
        ordinary_floor = ordinary * V // 1
        enlarged_floor = min(gaps) * V // 1
        print('variant %d H=%s cells=%d levels=%d ordinary=%d enlarged=%d paths=%d'
              % (variant, H, len(x) - 1, len(hs), ordinary_floor, enlarged_floor, len(table)))
        cert_variants.append({
            'H': H, 'low': low, 'high': high, 'rate': rate, 'cells': len(x) - 1,
            'levels': len(hs), 'nodes': nodes, 'left': left, 'right': right,
            'heights': heights, 'ordinary_floor': ordinary_floor,
            'enlarged_floor': enlarged_floor, 'levels_data': levels_data,
            'paths': table,
        })

    # Carry obstruction counterexamples at state p = 1 with the terminal rule
    # dropped: one degenerate triple with equal endpoints and three
    # non-degenerate triples with distinct endpoints, all of defect exactly -1.
    carry_phases = [('degenerate', None, (F('.1'), F('.6'), F('.1')))]
    for eps in (F(1, 1000), F(1, 10000), F(3, 1000)):
        carry_phases.append(('distinct', eps,
                             (F('.1'), F('.6') + eps, F('.1') + 2 * eps)))
    for label, eps, (p1, p2, p3) in carry_phases:
        if label == 'distinct':
            check(p1 != p3)
        carry_triple(p1, p2, p3)
    print('carry triples checked %d (1 degenerate, %d distinct-endpoint)'
          % (len(carry_phases), len(carry_phases) - 1))

    # Coefficient enclosures C(t) = sqrt(8 log_2(1/t)) for every benchmark rate.
    check(F(5810382, 10 ** 7) > F(5810363, 10 ** 7) > F(581036, 10 ** 6)
          > F(580733, 10 ** 6) > F(3629, 6250))
    rates = [(F(581036, 10 ** 6), 250327871650),
             (F(5810382, 10 ** 7), 250326998789),
             (F(5810363, 10 ** 7), 250327752623),
             (F(580733, 10 ** 6), 250448090869),
             (F(3629, 6250), 250484990840)]
    for t, d in rates:
        certify(t, d)
        print('rate %s coefficient_x10^11_floor=%d' % (t, d))
    check(1000000 ** 563 < (581036 ** 563 << 441) and 8 * 441 * 10 ** 8 < 563 * 25033 ** 2)
    print('integer power check 563 441 ok')
    print('PASS')

    if emit_path is not None:
        cert = {
            'format': 'folded-seam-exact-certificates-1',
            'parameters': {'b': str(b), 'g': str(g), 'l': str(l), 'j': str(j),
                           'c': str(c), 'h_grid': '(15*i-165)/10000 for i in 0..20',
                           'grid': NGRID, 'scale': V},
            'derived': {'A': str(A), 'B': str(B), 'J': str(J), 'D': str(D),
                        'L0': str(L0), 'c0': str(c0), 'x0': str(x0),
                        'kappa': str(kap), 'beta': str(beta), 'bend': str(bend),
                        'joint': str(joint), 'p_first': str(p), 'p_last': str(top)},
            'variants': [],
            'carry_counterexamples': [
                {'label': label, 'epsilon': (str(eps) if eps is not None else None),
                 'phases': [str(p1), str(p2), str(p3)]}
                for label, eps, (p1, p2, p3) in carry_phases],
            'c_bounds': [{'rate': str(t), 'floor_x10^11': d} for t, d in rates],
            'integer_power_check': {'base': 1000000, 'rate_num': 581036,
                                    'exponent': 563, 'shift': 441,
                                    'coefficient_lhs': '8*441*10^8',
                                    'coefficient_rhs': '563*25033^2'},
        }
        for cv in cert_variants:
            cert['variants'].append({
                'H': str(cv['H']), 'low': str(cv['low']), 'high': str(cv['high']),
                'rate': str(cv['rate']), 'cells': cv['cells'], 'levels': cv['levels'],
                'nodes': [str(t) for t in cv['nodes']],
                'left': [str(t) for t in cv['left']],
                'right': [str(t) for t in cv['right']],
                'heights': list(cv['heights']),
                'ordinary_slack_floor_x10^12': cv['ordinary_floor'],
                'enlarged_slack_floor_x10^12': cv['enlarged_floor'],
                'levels_data': [{k: (str(val) if isinstance(val, F) else val)
                                 for k, val in row.items()}
                                for row in cv['levels_data']],
                'paths': [{'coordinates': nc,
                           'rows': [{k: (str(val) if isinstance(val, F) else val)
                                     for k, val in spec.items()} for spec in plan]}
                          for nc, plan in cv['paths']],
            })
        text = json.dumps(cert, indent=1, sort_keys=True) + '\n'
        Path(emit_path).write_text(text, encoding='utf-8')
        print('certificates written ' + emit_path)
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
