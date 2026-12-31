"""Exact finite companion checks for the three Lean results (stdlib only)."""

from fractions import Fraction as Q
from math import comb, gcd


class Mismatch(ValueError):
    """An exact comparison failed."""


def check(label, actual, expected):
    if actual != expected:
        raise Mismatch(f"{label}: got {actual}, expected {expected}")


def require_rejection(label, actual, expected):
    try:
        check(label, actual, expected)
    except Mismatch:
        return
    raise RuntimeError(f"missed rejection control: {label}")


def norm_sq(v):
    x, y = v
    return x*x + y*y


def rotate(v):
    x, y = v
    return (3*x - 4*y)/5, (4*x + 3*y)/5


def flight(v):
    x, y = v
    return x/2, y/3


def correction_checks():
    # Scalar absolute value is a norm. Include both terminal signs and
    # the equality threshold, as well as a rational nonintegral inlet.
    tested = 0
    for a in (Q(1), Q(4, 3), Q(2)):
        for k in (Q(0), Q(1, 3), Q(1, 2), Q(7, 8)):
            for returned in (-k*a, Q(0), k*a):
                for phi in (Q(0), (1-k)/2, -(1-k)/2, 1-k, k+1):
                    residual = abs(a-returned-phi)
                    check("return contraction", abs(returned) <= k*abs(a), True)
                    check("correction lower bound", residual >= 1-k-abs(phi), True)
                    if abs(phi) < 1-k:
                        check("positive correction", residual > 0, True)
                    if 2*abs(phi) <= 1-k:
                        check("half gap", 2*residual >= 1-k, True)
                    tested += 1

    check("sharp lower bound", abs(Q(1)-Q(1, 2)-Q(1, 4)), Q(1, 4))
    check("threshold equality", abs(Q(1)-Q(1, 2)-Q(1, 2)), Q(0))
    require_rejection("threshold strictness", abs(Q(1)-Q(1, 2)-Q(1, 2)) > 0, True)

    # Reproduce the two-prime ordered-flight witness and independently
    # check the integer numerators used in Lean at every step.
    initial = (Q(1), Q(2))
    v = initial
    numerator = (1, 2)
    loss = Q(0)
    loss_numerator = 0
    for m in range(1, 7):
        x, y = v
        w = rotate(flight(v))
        loss += Q(3, 4)*x*x + Q(8, 9)*y*y
        a, b = w
        xn, yn = numerator
        numerator = (9*xn-8*yn, 12*xn+6*yn)
        loss_numerator = 900*loss_numerator + 675*xn*xn + 800*yn*yn
        check("integer orbit", tuple(Q(t, 30**m) for t in numerator), w)
        check("integer loss", Q(loss_numerator, 900**m), loss)
        check("ordered loss", norm_sq(initial)-norm_sq(w), loss)
        check("contraction", norm_sq(w) <= norm_sq(initial)/4**m, True)
        check("Plucker", norm_sq(v)*norm_sq(w)-(x*a+y*b)**2, (x*b-y*a)**2)
        check("strict residual", (x-a)**2+(y-b)**2 >= norm_sq(v)/4, True)
        v = w
    require_rejection("commuting factors", flight(rotate(initial)), rotate(flight(initial)))
    print(f"Correction: {tested} scalar instances and six two-prime steps PASS")


def totient(n):
    return sum(gcd(j, n) == 1 for j in range(1, n+1))


def arithmetic_checks():
    f0, f1 = 0, 1
    for m in range(202):
        check(f"Pascal diagonal {m}", sum(comb(m-k, k) for k in range(m//2+1)), f1)
        f0, f1 = f1, f0+f1

    phi = [0] + [totient(n) for n in range(1, 201)]
    for n in range(1, 201):
        words = []
        for j in range(1, n+1):
            word = (1,)*(j-1) + (2,) + (1,)*(n-j)
            check("total size", sum(word), n+1)
            check("one domino", word.count(2), 1)
            check("one-based start", word.index(2)+1, j)
            if gcd(j, n) == 1:
                words.append(word)
        check("distinct words", len(set(words)), len(words))
        check("marked domino count", len(words), phi[n])

        divisors = [d for d in range(1, n+1) if n % d == 0]
        scaled = [(n//d)*j for d in divisors for j in range(1, d+1) if gcd(j, d) == 1]
        check("gcd partition", sorted(scaled), list(range(1, n+1)))
        check("totient convolution", sum(phi[d] for d in divisors), n)
    require_rejection("unfiltered starts", 4, phi[4])
    require_rejection("omitted divisor", sum(phi[d] for d in (1, 2, 3, 4, 6)), 12)
    print("Pascal m=0..201, marked words and totient convolution n=1..200 PASS")


def sphere_checks():
    wallis = Q(1)
    for m in range(1, 31):
        central = comb(2*m, m)
        even = Q(m*central, 4**m)
        odd_coeff = Q(4**m, central)
        factor = Q(4*m*m, 4*m*m-1)
        wallis *= factor
        closed = Q(16**m, (2*m+1)*central**2)
        check("sphere product", even*odd_coeff, m)
        check("sphere quotient", even/odd_coeff, Q(m*central**2, 16**m))
        check("Wallis closed form", wallis, closed)
        check("sphere quotient times Wallis", (even/odd_coeff)*closed, Q(m, 2*m+1))
        check("central binomial step", (m+1)*comb(2*(m+1), m+1), (4*m+2)*central)
    require_rejection("missing central binomial square", Q(16**2, 5*comb(4, 2)), Q(16**2, 5*comb(4, 2)**2))
    print("Sphere ratios and Wallis partial products m=1..30 PASS")


def main():
    correction_checks()
    arithmetic_checks()
    sphere_checks()
    print("PASS exact finite checks and rejection controls")


if __name__ == "__main__":
    main()
