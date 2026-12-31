#!/usr/bin/env python3
"""Battery for the poly_pure upgrade (independent cross-check (repeated factors)): repeated pure factors
and products of distinct pure quadratics must be recognized EXACTLY; impure
cases must still be flagged; unprovable cases must fail closed.
Pure stdlib, zero floats, fail-closed (raise on any unexpected result)."""
import os
import sys
from fractions import Fraction as F
sys.path.append(os.path.dirname(os.path.abspath(__file__)))
from tannakian_core import poly_pure, poly_mul

def fail(msg):
    raise ValueError(msg)

def P(*cs):
    """ascending coeffs helper"""
    return [F(c) for c in cs]

def sq(f):
    """square of ascending-coeff poly f"""
    return poly_mul(f, f)

# canonical pure quadratics at Q=1
W4 = P(1, F(-6, 5), 1)        # x^2 - 6/5 x + 1  (roots (3±4i)/5, |.|^2=1)
X2P1 = P(1, 0, 1)             # x^2 + 1           (roots ±i)
IMPQ = P(1, -3, 1)            # x^2 - 3x + 1     (n=1=Q but disc=5>0: real, impure)

cases = [
    # (name, poly, Q, expected_pure)
    ("W4 repeated (repeated-factor example)", sq(W4), F(1), True),
    ("(x^2+1)^2 repeated", sq(X2P1), F(1), True),
    ("(x^2+1)^3 repeated", poly_mul(sq(X2P1), X2P1), F(1), True),
    ("two distinct pure quadratics", poly_mul(X2P1, W4), F(1), True),
    ("W4^2 * (x-1)", poly_mul(sq(W4), P(-1, 1)), F(1), True),
    ("(x-2)^2 repeated impure linear", sq(P(-2, 1)), F(1), False),
    ("impure quadratic repeated", sq(IMPQ), F(1), False),
    ("pure * impure quadratic product", poly_mul(X2P1, IMPQ), F(1), False),
    ("W4^2 * (x^2+1)^2 deg-8 repeated mix", poly_mul(sq(W4), sq(X2P1)), F(1), True),
    # corrected-test reproductions (must be unchanged)
    ("(3±4i)/5 charpoly", W4, F(1), True),
    ("±i", X2P1, F(1), True),
    ("1±i√3 (x^2-2x+4, Q=4)", P(4, -2, 1), F(4), True),
    ("eig 2, q=1 (impure)", P(-2, 1), F(1), False),
    ("±√2, Q=2 (x^2-2 pure real pair)", P(-2, 0, 1), F(2), True),
    ("x^2-3 at Q=2 (impure)", P(-3, 0, 1), F(2), False),
    # fail-closed cases (must return False with 'unproven', never silently pass)
    ("irreducible quartic x^4+2 fail-closed", P(2, 0, 0, 0, 1), F(1), False),
    ("irreducible cubic x^3-2 fail-closed", P(-2, 0, 0, 1), F(1), False),
    # rational-root loop order: x^4-5x^2+4=(x^2-1)(x^2-4), r=2 impure
    ("(x^2-1)(x^2-4) at Q=1 (r=2 impure)", P(4, 0, -5, 0, 1), F(1), False),
    ("(x^2-1)^2 at Q=1 (r=±1 pure, repeated)", sq(P(-1, 0, 1)), F(1), True),
]

npass = 0
for name, poly, Q, expected in cases:
    ok, reason = poly_pure(poly, Q)
    status = "PASS" if ok == expected else "FAIL"
    if ok != expected:
        fail(f"{status}: {name}: expected pure={expected}, got {ok} ({reason})")
    # fail-closed check: unproven cases must say 'unproven'
    if not expected and not ok and "unproven" not in reason and "not pure" not in reason \
       and "r^2!=" not in reason and "quadratic not pure" not in reason:
        fail(f"FAIL-CLOSED VIOLATION: {name}: reason={reason!r}")
    print(f"  [{status}] {name}: pure={ok} ({reason})")
    npass += 1
print(f"\nALL {npass} BATTERY CASES PASS")
