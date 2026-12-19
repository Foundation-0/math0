"""Alternation certificates at algebraic extrema, with rational isolating intervals."""

from fractions import Fraction as Q

from .poly import (ONE, ZERO, add, derivative, divide, mul, reject, require,
                   scale, trim, value)
from .recurrence import family


def _basis(n, t, u):
    require(len(t) == n + 1 and len(u) == n and t[-1] == 1 << (n - 1),
            "incorrect monic scaling")
    require(derivative(t) == scale(u, n), "T' differs from n U")
    pell = add(mul(t, t), mul((1, 0, -1), mul(u, u)))
    require(pell == ONE, "Pell norm bound failed")


def _moments(n, t, u):
    """Traces of multiplication by x^k/F' in Q[x]/F, k < n."""
    f = mul((-1, 0, 1), u)
    inverse = add(scale(t, Q(1, n)), scale((0,) + u, Q(-1, 2*n*n)))
    require(divide(mul(derivative(f), inverse), f)[1] == ONE,
            "invalid inverse of the nodal derivative")
    powers = [inverse]
    for _ in range(2*n - 1):
        powers.append(divide((0,) + powers[-1], f)[1])
    moments = []
    for k in range(n):
        # Column j holds the coefficients of x^(k+j)/F' modulo F.
        columns = powers[k:k + n + 1]
        trace = sum((p[j] for j, p in enumerate(columns) if j < len(p)), Q(0))
        require(trace == 0, "a monomial breaks the alternation identity")
        moments.append(trace)
    return inverse, moments


def _isolate(n, u):
    # The smallest gap between consecutive extrema is at least 2/n^2.
    d = n * n + 1
    one = Q(1)
    boxes = [(one, one)]
    right, ur = one, value(u, one)
    for j in range(d - 1, -d - 1, -1):
        left = Q(j, d)
        ul = value(u, left)
        if ul == 0:
            boxes.append((left, left))
        elif ul * ur < 0:
            boxes.append((left, right))
        right, ur = left, ul
    boxes.append((-one, -one))
    return tuple(boxes)


def _check_boxes(n, t, u, boxes):
    require(len(boxes) == n + 1 and boxes[0] == (1, 1) and boxes[-1] == (-1, -1),
            "incorrect list of extrema")
    for k, (a, b) in enumerate(boxes):
        require(a <= b and (k == 0 or b < boxes[k - 1][0]),
                "unordered or overlapping intervals")
        s = (-1) ** k
        if a == b:
            require(value(t, a) == s and (abs(a) == 1 or value(u, a) == 0),
                    "incorrect point extremum")
        else:
            require(s * value(u, a) > 0 > s * value(u, b),
                    "missing or reversed root crossing")


def _setup(n):
    if type(n) is not int or n < 1:
        raise ValueError("expected a positive degree")
    t, u = family("T", n)[-1], family("U", n - 1)[-1]
    _basis(n, t, u)
    boxes = _isolate(n, u)
    _check_boxes(n, t, u, boxes)
    return t, u, boxes


def _margin(q, k, a, b):
    """Lower bound on (-1)^k q throughout [a,b] by interval Horner."""
    low = high = Q(0)
    for c in reversed(q):
        products = (a * low, b * low, a * high, b * high)
        low, high = min(products) + c, max(products) + c
    return low if k % 2 == 0 else -high


def _check_witness(n, t, u, boxes, proof):
    k, box = proof["k"], proof["interval"]
    q, bound = proof["q"], proof["excess_lower"]
    require(q == trim(q) and q != ZERO and len(q) <= n, "invalid perturbation")
    require(0 <= k <= n, "invalid extremum index")
    _check_boxes(n, t, u, boxes[:k] + (box,) + boxes[k + 1:])
    require(bound > 0 and _margin(q, k, *box) == bound, "uncertified strict excess")


def _solve(n, t, u, boxes, coefficients):
    q = tuple(coefficients)
    if not all(isinstance(c, (int, Q)) for c in q):
        raise TypeError("use integer or Fraction coefficients")
    q = trim(tuple(map(Q, q)))
    if q == ZERO or len(q) > n:
        raise ValueError("expected a nonzero perturbation of degree below n")

    # Refine all unresolved roots together. A tie at one root cannot block another.
    active = dict(enumerate(boxes))
    while active:
        refined = {}
        for k, (a, b) in active.items():
            bound = _margin(q, k, a, b)
            if bound > 0:
                proof = {"q": q, "k": k, "interval": (a, b), "excess_lower": bound}
                _check_witness(n, t, u, boxes, proof)
                return proof
            if a < b:
                mid = (a + b) / 2
                sign = (-1) ** k * value(u, mid)
                if sign == 0:
                    refined[k] = (mid, mid)
                elif sign > 0:
                    refined[k] = (mid, b)
                else:
                    refined[k] = (a, mid)
        active = refined
    raise ArithmeticError("no strict excess at any extremum")


def witness(n, q):
    """Find an extremum where adding q (ascending powers) increases the norm."""
    return _solve(n, *_setup(n), q)


def records():
    for n in range(1, 17):
        t, u, boxes = _setup(n)
        inverse, moments = _moments(n, t, u)
        norm = Q(1, 1 << (n - 1))
        smaller = family("T", max(n - 2, 0))[-1]
        examples = [scale(smaller, -norm / 2)]
        if n >= 3:
            tied = (0,) * (n - 3) + (1, 0, -1)
            if n % 4 == 0:
                # Remove just the conjugate pair at ±1/sqrt(2) from the root set.
                tied, rem = divide(mul((-1, 0, 1), u), (-1, 0, 2))
                require(rem == ZERO, "missing conjugate roots")
            examples.append(scale(tied, Q(1, 3**n)))
        proofs = [_solve(n, t, u, boxes, q) for q in examples]
        if n % 4 == 0:
            require(proofs[1]["k"] == n // 4, "missed the only positive excess")
        yield {
            "n": n,
            "norm": norm,
            "inverse_derivative": inverse,
            "moments": moments,
            "extrema": boxes,
            "signs": [(-1) ** k for k in range(n + 1)],
            "witnesses": proofs,
        }


def mutations():
    n = 5
    t, u, boxes = _setup(n)
    proof = _solve(n, t, u, boxes, (1, 0, -1))

    killed = reject(_basis, n, t[:-1] + (1,), u)
    killed += reject(_basis, n, t, u[:-1] + (0,))
    killed += reject(_basis, n, (t[0] + 1,) + t[1:], u)
    killed += reject(_moments, n, t, scale(u, -1))
    killed += reject(_check_boxes, n, t, u, boxes[1:])
    for change in (
        {"interval": (Q(0), Q(0))},
        {"k": proof["k"] + 1},
        {"excess_lower": proof["excess_lower"] + 1},
        {"q": (-1, 0, 1)},
        {"q": ZERO},
        {"q": (0,) * n + (1,)},
    ):
        killed += reject(_check_witness, n, t, u, boxes, {**proof, **change})
    return killed
