#!/usr/bin/env python3
"""Blaschke off-line-zero diagnostic, in exact Gaussian-rational arithmetic.

Question. Suppose an argument writes Delta_phys(s) = E(s) b*(s), b*(s) = zeta(s)/zeta(s+1),
and supports "E is a holomorphic unit" by computing E := Delta_phys / b* and checking
it numerically on the critical line or in the anchor half-plane Re s >= 1. Can such a
check see an off-line zero of the target?

Replace b* by the mock b~ = B b*, with a planted zero at rho0 = sigma0 + i t0
(sigma0 != 1/2) and the mirror factor

    B(s) = (s - rho0)(s - conj rho0) / ((s - (1 - conj rho0))(s - (1 - rho0))).

Then E_mock = Delta_phys / b~ = E / B, and the following hold exactly:

  K1  |s - rho0|^2 - |s - (1 - conj rho0)|^2 = (1 - 2 sigma0)(2 sigma - 1) for s = sigma + i t,
      so |B| = 1 on Re s = 1/2, and B has the same sign law in sigma - 1/2 as the
      prime-cell norm defect.
  K2  On Re s >= 1, B has no zero and no pole: |s - rho0| >= 1 - sigma0 and
      |s - (1 - conj rho0)| >= sigma0, both positive rationals.
  K3  B(rho0) = 0, so E_mock = E/B has a pole at the off-line point rho0 (where E != 0).
  K4  |B(rho0 + 1/k)|^2 decreases to 0 (checked to k = 2000): the pole is visible only by evaluating inside the strip,
      off the line, near rho0.

So a critical-line modulus check is blind to the planted zero, and an anchor-region
check sees a holomorphic, zero-free E_mock. The test has power only if E is shown to be
bounded and zero-free in the strip by an argument that does not use the target.

Integers, Fractions and Gaussian rationals only; no floats, no assert statements.
"""
from fractions import Fraction as Q
import sys

FAILS = []
COUNTS = {}
NEG = {"pass": 0, "total": 0, "tags": []}
POS = {"pass": 0, "total": 0, "tags": []}


def check(tag, cond, detail=""):
    COUNTS[tag] = COUNTS.get(tag, 0) + 1
    if not cond:
        FAILS.append(f"{tag}: {detail}")


def reject(tag, claim_holds, detail=""):
    NEG["total"] += 1
    NEG["tags"].append(tag)
    if claim_holds:
        FAILS.append(f"{tag} NOT REJECTED: {detail}")
    else:
        NEG["pass"] += 1


def confirm(tag, ok, detail=""):
    """A positive check: restates a property of the diagnostic that holds. It is not a negative
    control, because no wrong claim is perturbed, and it is reported separately."""
    POS["total"] += 1
    POS["tags"].append(tag)
    if ok:
        POS["pass"] += 1
    else:
        FAILS.append(f"{tag} FAILED: {detail}")


class G:
    __slots__ = ("re", "im")

    def __init__(self, re, im=0): self.re, self.im = Q(re), Q(im)
    def __add__(self, o): o = gq(o); return G(self.re + o.re, self.im + o.im)
    __radd__ = __add__
    def __sub__(self, o): o = gq(o); return G(self.re - o.re, self.im - o.im)
    def __rsub__(self, o): return gq(o) - self

    def __mul__(self, o):
        o = gq(o)
        return G(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)
    __rmul__ = __mul__

    def conj(self): return G(self.re, -self.im)
    def n2(self): return self.re * self.re + self.im * self.im

    def __truediv__(self, o):
        o = gq(o)
        n = o.n2()
        if n == 0:
            raise RuntimeError("division by zero in Q[i]")
        w = self * o.conj()
        return G(w.re / n, w.im / n)

    def __eq__(self, o): o = gq(o); return self.re == o.re and self.im == o.im
    def __hash__(self): return hash((self.re, self.im))
    def is_zero(self): return self.re == 0 and self.im == 0


def gq(x): return x if isinstance(x, G) else G(x)


def num_den(s, rho):
    one = G(1)
    num = (s - rho) * (s - rho.conj())
    den = (s - (one - rho.conj())) * (s - (one - rho))
    return num, den


def B(s, rho):
    num, den = num_den(s, rho)
    return num / den


RHO0 = G(Q(7, 10), Q(1413, 100))          # rational stand-in for 0.7 + 14.13 i
PLANTS = [RHO0, G(Q(3, 5), Q(2102, 100)), G(Q(9, 10), 25), G(Q(51, 100), Q(3, 2))]
T_GRID = [Q(k, 4) for k in range(-120, 121)] + [Q(1413, 100) + Q(j, 1000) for j in range(-20, 21)]

for rho in PLANTS:
    s0 = rho.re
    # K1: exact modulus identity and |B| = 1 on the critical line
    for sigma in [Q(k, 8) for k in range(-8, 17)]:
        for t in T_GRID[::7]:
            s = G(sigma, t)
            lhs = (s - rho).n2() - (s - (G(1) - rho.conj())).n2()
            check("K1", lhs == (1 - 2 * s0) * (2 * sigma - 1), "modulus identity")
    for t in T_GRID:
        s = G(Q(1, 2), t)
        num, den = num_den(s, rho)
        check("K1", num.n2() == den.n2() and not den.is_zero(), f"|B(1/2 + i t)| = 1, t={t}")
    # sign law: |B| < 1 on Re s > 1/2 and > 1 on Re s < 1/2 (sigma0 > 1/2), away from poles
    for sigma in [Q(5, 8), Q(3, 4), Q(1), Q(2)]:
        for t in T_GRID[::11]:
            num, den = num_den(G(sigma, t), rho)
            check("K1", num.n2() < den.n2(), "contracting right of the line")
            num, den = num_den(G(1 - sigma, t), rho)
            if not num.is_zero():
                check("K1", num.n2() > den.n2(), "expanding left of the line")
    # K2: on Re s >= 1, |s - rho0|^2 >= (sigma - sigma0)^2 >= (1 - sigma0)^2 > 0, and
    #     |s - (1 - conj rho0)|^2 >= (sigma - 1 + sigma0)^2 >= sigma0^2 > 0
    check("K2", 1 - s0 > 0 and s0 > 0, "margins positive")
    for sigma in [Q(1), Q(9, 8), Q(3, 2), Q(2), Q(3)]:
        for t in T_GRID[::5]:
            s = G(sigma, t)
            for f in ((s - rho), (s - rho.conj())):
                check("K2", f.n2() >= (1 - s0) ** 2, "numerator margin")
            for f in ((s - (G(1) - rho.conj())), (s - (G(1) - rho))):
                check("K2", f.n2() >= s0 * s0, "denominator margin")
            check("K2", not B(s, rho).is_zero(), "B zero-free on anchor region")
    # K3: planted zeros
    check("K3", num_den(rho, rho)[0].is_zero() and not num_den(rho, rho)[1].is_zero(), "B(rho0) = 0")
    check("K3", num_den(rho.conj(), rho)[0].is_zero(), "B(conj rho0) = 0")
    # K4: |B(rho0 + 1/k)|^2 decreases to 0, below (1/k)^2 * C
    prev = None
    for k in list(range(1, 60)) + list(range(60, 2001, 20)):
        v = B(rho + G(Q(1, k)), rho).n2()
        if prev is not None:
            check("K4", v < prev, "monotone approach to the planted zero")
        prev = v
    check("K4", prev < Q(1, 100), "|B(rho0 + 1/2000)|^2 < 1/100")

# ---------------------------------------------------------------- positive checks
# These restate K1-K3 at the planted zero RHO0 (and two variants). They pass when the stated
# property holds; no wrong claim is perturbed, so they are not negative controls.
blind = all(num_den(G(Q(1, 2), t), RHO0)[0].n2() == num_den(G(Q(1, 2), t), RHO0)[1].n2() for t in T_GRID)
confirm("PC01-line-blind", blind, "|B| = 1 on Re s = 1/2, so a critical-line |E| check cannot separate E from E/B")
anchor_clean = all(not B(G(sig, t), RHO0).is_zero() for sig in [Q(1), Q(2), Q(3)] for t in T_GRID[::3])
confirm("PC02-anchor-clean", anchor_clean, "B is zero-free on Re s >= 1, so an anchor-region check does not flag E/B")
confirm("PC03-zero-at-rho0", num_den(RHO0, RHO0)[0].is_zero(), "B(rho0) = 0, so E/B has a pole at rho0 inside Re s > 1/2")
on_line = G(Q(1, 2), Q(1413, 100))
confirm("PC04-on-line-plant", all(B(G(sig, t), on_line) == G(1) for sig in [Q(1, 3), Q(2)] for t in T_GRID[::13]),
        "an on-line planted zero cancels identically (B = 1)")
left = G(Q(3, 10), Q(1413, 100))
confirm("PC05-left-plant", num_den(G(1) - left.conj(), left)[1].is_zero(),
        "B has a pole at 1 - conj rho0 for a left-planted zero")

# ---------------------------------------------------------------- negative controls
# Each perturbs a statement; the perturbed claim must be shown to fail.
bad_pair = all((G(Q(1, 2), t) - RHO0).n2() * (G(Q(1, 2), t) - RHO0.conj()).n2()
               == (G(Q(1, 2), t) - (G(1) + RHO0.conj())).n2() * (G(Q(1, 2), t) - (G(1) + RHO0)).n2()
               for t in T_GRID[::9])
reject("BC01-wrong-pairing", bad_pair, "mis-paired mirror (1 + conj rho0) is unimodular on the line")
reject("BC02-off-line-unimodular", B(G(Q(3, 4), Q(1413, 100)), RHO0).n2() == 1, "|B| = 1 at sigma = 3/4")

EXPECTED_NC = 2
EXPECTED_PC = 5
if len(set(NEG["tags"])) != EXPECTED_NC or NEG["total"] != EXPECTED_NC:
    FAILS.append(f"negative-control registry: ran {NEG['total']} of {EXPECTED_NC}")
if len(set(POS["tags"])) != EXPECTED_PC or POS["total"] != EXPECTED_PC:
    FAILS.append(f"positive-check registry: ran {POS['total']} of {EXPECTED_PC}")
for tag in sorted(COUNTS):
    sys.stdout.write(f"{tag} checks={COUNTS[tag]}\n")
sys.stdout.write(f"TOTAL checks={sum(COUNTS.values())} fails={len(FAILS)}\n")
sys.stdout.write(f"NEGATIVE_CONTROLS={NEG['pass']}/{NEG['total']}\n")
sys.stdout.write(f"POSITIVE_CHECKS={POS['pass']}/{POS['total']}\n")
if FAILS:
    for f in FAILS[:20]:
        sys.stdout.write(f"FAIL {f}\n")
    raise RuntimeError(f"{len(FAILS)} failures")
sys.stdout.write("BLASCHKE_DIAGNOSTIC=PASS\n")
