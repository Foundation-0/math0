"""Exact arithmetic and index checks for the shorter odd cycle argument.

Verify the numerical margins, the concavity and one-variable identities
and the assignment of failures to maximal runs of heavy joins.
The graph and compactness arguments are written proofs.
"""
from fractions import Fraction
from itertools import product


def check(ok, why):
    if not ok:
        raise ValueError(why)


def constants():
    root = Fraction(1414, 1000)
    gamma = 2*root - 2
    delta = Fraction(59, 125)
    check(root**2 < 2, "lower bound for sqrt(2)")
    check(delta < Fraction(1, 2) and 17*delta > 8, "light center")
    check(3*gamma > 2+delta, "at most one change")
    check(5*gamma > 4, "at most four heavy joins")
    check(2*gamma > 2*delta, "singleton run")
    check(4*gamma > 7*delta, "two heavy joins")
    check(2*gamma + 5*root - 4 > 9*delta, "outermost position")
    for n in (3, 4):
        check(2*n*gamma > (n+7)*delta, "longer run")


def identities():
    # Both sides have degree <= 3 in each variable, so equality on
    # four distinct values per variable proves polynomial identity.
    for a, r, u, v in product(range(4), repeat=4):
        h = u+v
        num = 2*h*(a+r*u)*(a+r*v) - (2*a+r*h)*(u*(a+r*v) + v*(a+r*u))
        check(num == a*r*(u-v)**2, "concavity identity")
    for t in range(4):
        r = 1+t
        check((2*r+1)*(r-4*t*t) == 3+5*t-10*t*t-8*t**3, "ratio bound")
        check(8*(5*t-10*t*t) + 5*(4*t-1)**2 == 5, "quadratic maximum")


def positions():
    # Translate a maximal run of heavy joins to 0,...,n-1 with
    # incident centers 0,...,n. All indices in each test have span
    # below 17, so there is no ambiguity on a cycle of length >= 17.
    checked = 0
    for n in range(1, 5):
        for length, sign, anchor in product(range(1, 4), (-1, 1), range(n)):
            required = [2] if length == 1 else [length, length+1]
            # Positive direction sends join j to center+j.
            # Negative direction sends it to center-j-1.
            def offset(j):
                return j if sign == 1 else -j-1

            center = anchor-offset(required[0])
            indices = {center+offset(j) for j in required}
            if not indices <= set(range(n)) or 0 <= center <= n:
                continue
            checked += 1
            check(-3 <= center <= n+3, "failure too far from run")
            if n == 1:
                check(length == 1 and center in (-2, 3), "singleton position")
                neighbor = center+offset(1)
                check(neighbor == (-1 if center == -2 else 1), "wrong shortfall charge")
            if n == 2 and center in (-3, n+3):
                check(length == 3 and indices == {0, 1}, "outermost witness")
                check({center+offset(j) for j in range(2, 6)} == {-1, 0, 1, 2},
                      "outermost window")
    return checked


if __name__ == "__main__":
    constants()
    identities()
    print("PASS, constants, polynomial identities and", positions(), "failure positions")
