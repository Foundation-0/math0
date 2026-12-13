"""Primitive positive forms, proper composition and a norm obstruction."""

from math import gcd, isqrt


DISCRIMINANTS = (-3, -4, -7, -8, -11, -19, -43, -67, -163,
                 -20, -23, -39, -47, -71, -84, -120, -420)


def enumerate_forms(d):
    """List primitive reduced forms in lexicographic order, including boundary ties once."""
    if type(d) is not int or d >= 0 or d % 4 not in (0, 1):
        raise ValueError("expected a negative discriminant")
    forms = []
    for a in range(1, isqrt(-d // 3) + 1):
        for b in range(-a + (a + d) % 2, a + 1, 2):
            c, rem = divmod(b * b - d, 4 * a)
            if rem or c < a or (b < 0 and (-b == a or a == c)):
                continue
            if gcd(a, b, c) == 1:
                forms.append([a, b, c])
    return forms


def transform(form, matrix):
    """Coefficients of f(p*x + q*y, r*x + s*y) for row-major M."""
    a, b, c = form
    p, q, r, s = matrix
    return [a*p*p + b*p*r + c*r*r,
            2*a*p*q + b*(p*s + q*r) + 2*c*r*s,
            a*q*q + b*q*s + c*s*s]


def reduce_form(form):
    """Return the reduced representative and the accumulated change of basis."""
    a, b, c = form
    if any(type(v) is not int for v in (a, b, c)) or a <= 0 or b*b >= 4*a*c:
        raise ValueError("expected a positive definite integral form")
    p, q, r, s = 1, 0, 0, 1
    while True:
        k = (a - b) // (2 * a)  # shear into -a < b <= a
        b, c = b + 2*a*k, c + b*k + a*k*k
        q, s = q + k*p, s + k*r
        if a < c or (a == c and b >= 0):
            return [a, b, c], [p, q, r, s]
        a, b, c = c, -b, a
        p, q, r, s = q, -p, s, -r


def _coprime_basis(a, form):
    # For each odd prime dividing a, a primitive quadratic has at most
    # two forbidden slopes. At 2, at least one of the two charts works.
    # The Chinese remainder theorem then gives a slope modulo a.
    for t in range(a):
        for matrix in ([1, 0, t, 1], [t, -1, 1, 0]):
            candidate = transform(form, matrix)
            if gcd(candidate[0], a) == 1:
                return candidate, matrix
    raise ValueError("no primitive coprime representative")


def _compose(f, g, d):
    a, b, _ = f
    (u, v, _), (p, q, r, s) = _coprime_basis(a, g)
    # B = b mod 2a and B = v mod 2u. Center the solution modulo 2au.
    k = ((v - b) // 2 * pow(a, -1, u)) % u
    if b + 2*a*k > a*u:
        k -= u
    middle = b + 2*a*k
    shift = (middle - v) // (2*u)
    product = [a*u, middle, (middle*middle - d) // (4*a*u)]
    result, matrix = reduce_form(product)
    return result, {"left": [1, k, 0, 1], "right": [p, q + shift*p, r, s + shift*r],
                    "product": product, "reduction": matrix}


def _invariants(table):
    h = len(table)
    if h == 1:
        return []
    if all(row[i] == 0 for i, row in enumerate(table)):
        return [2] * (h.bit_length() - 1)
    # All remaining groups in this finite family have a generator.
    return [h]


def records():
    for d in DISCRIMINANTS:
        forms = enumerate_forms(d)
        table, witnesses = [], []
        for f in forms:
            row, proofs = [], []
            for g in forms:
                reduced, proof = _compose(f, g, d)
                row.append(forms.index(reduced))
                proofs.append(proof)
            table.append(row)
            witnesses.append(proofs)
        yield {"kind": "class_group", "d": d, "forms": forms, "bound": isqrt(-d // 3),
               "table": table, "invariants": _invariants(table), "witnesses": witnesses}

    factors = [[[2, 0], [3, 0]], [[1, 1], [1, -1]]]
    norms = [[x*x + 5*y*y for x, y in pair] for pair in factors]
    obstructions = [[n, [isqrt(n - 5*y*y) for y in range(isqrt(n // 5) + 1)]]
                    for n in (2, 3)]
    yield {"kind": "factorization", "d": -20, "value": [6, 0],
           "factors": factors, "norms": norms, "obstructions": obstructions}


def _check(condition, message):
    if not condition:
        raise ValueError(message)


def _vector(values, size):
    return (type(values) is list and len(values) == size
            and all(type(v) is int for v in values))


def _image(form, matrix):
    """Verify properness and recover coefficients by evaluating on three vectors."""
    _check(_vector(matrix, 4), "expected a two by two matrix")
    p, q, r, s = matrix
    _check(p*s - q*r == 1, "change of basis outside SL(2,Z)")
    a, b, c = form

    def value(x, y):
        return a*x*x + b*x*y + c*y*y

    first, last = value(p, r), value(q, s)
    return [first, value(p + q, r + s) - first - last, last]


def _check_forms(d, bound, forms):
    _check(type(bound) is int and bound > 0 and 3*bound**2 <= -d < 3*(bound + 1)**2,
           "incorrect leading coefficient bound")
    _check(type(forms) is list and all(_vector(f, 3) for f in forms), "invalid forms")
    # Independently scan by signed b, with no parity pruning.
    expected = []
    for b in range(-bound, bound + 1):
        for a in range(max(abs(b), 1), bound + 1):
            c = (b*b - d) // (4*a)
            if b*b - 4*a*c != d or a > c or gcd(a, b, c) != 1:
                continue
            if b >= 0 or (abs(b) < a and a < c):
                expected.append([a, b, c])
    _check(forms == sorted(expected), "incorrect reduced representatives")


def _check_product(f, g, result, proof, d):
    _check(type(proof) is dict and proof.keys() == {"left", "right", "product", "reduction"},
           "invalid composition witness")
    a, b, _ = _image(f, proof["left"])
    u, v, _ = _image(g, proof["right"])
    _check(b == v and gcd(a, u) == 1, "operands are not concordant")
    product = proof["product"]
    _check(_vector(product, 3) and product[:2] == [a*u, b] and b*b - 4*a*u*product[2] == d,
           "invalid Dirichlet product")
    _check(_image(product, proof["reduction"]) == result, "incorrect product class")


def _check_group(table, invariants):
    h = len(table)
    indices = list(range(h))
    _check(table[0] == indices, "wrong principal class")
    orders = []
    for i, row in enumerate(table):
        _check(sorted(row) == indices, "missing inverse or duplicate product")
        for j in indices:
            _check(row[j] == table[j][i], "noncommutative product")
            for k in indices:
                _check(table[row[j]][k] == row[table[j][k]], "nonassociative product")
        power = 0
        for order in range(1, h + 1):
            power = row[power]
            if power == 0:
                orders.append(order)
                break
        else:
            raise ValueError("invalid class order")

    _check(type(invariants) is list and _vector(invariants, len(invariants)),
           "invalid invariant factors")
    if h == 1:
        _check(invariants == [], "nontrivial invariants")
    elif max(orders) == h:
        _check(invariants == [h], "incorrect cyclic order")
    else:
        _check(max(orders) == 2 and 2**len(invariants) == h
               and all(n == 2 for n in invariants), "incorrect elementary abelian group")


def _check_factorization(record):
    _check(record.keys() == {"kind", "d", "value", "factors", "norms", "obstructions"},
           "invalid factorization fields")
    _check(record["d"] == -20 and record["value"] == [6, 0]
           and record["factors"] == [[[2, 0], [3, 0]], [[1, 1], [1, -1]]],
           "incorrect factorization claim")
    blocked = set()
    for target, roots in record["obstructions"]:
        _check(target in (2, 3) and _vector(roots, 1), "invalid norm target")
        # For larger |y| the second summand alone exceeds the target.
        _check(5 * len(roots)**2 > target, "incomplete norm search")
        for y, root in enumerate(roots):
            _check(0 <= root and root**2 < target - 5*y*y < (root + 1)**2,
                   "invalid nonsquare witness")
        blocked.add(target)
    _check(len(record["obstructions"]) == 2 and blocked == {2, 3}, "missing obstruction")
    norms = []
    for pair in record["factors"]:
        (a, b), (c, e) = pair
        _check([a*c - 5*b*e, a*e + b*c] == record["value"], "wrong product")
        row = []
        for x, y in pair:
            n = x*x + 5*y*y
            # A splitting into nonunits forces a proper norm divisor.
            _check(n > 1 and all(k in blocked for k in range(2, n) if n % k == 0),
                   "irreducibility unproved")
            row.append(n)
        norms.append(row)
    _check(norms == record["norms"] and set(norms[0]).isdisjoint(norms[1]),
           "factor norms fail to distinguish associates")


def verify(record):
    """Check one certificate without invoking composition, reduction or enumeration."""
    try:
        if record["kind"] == "factorization":
            _check_factorization(record)
            return
        _check(record["kind"] == "class_group" and record.keys() ==
               {"kind", "d", "bound", "forms", "table", "invariants", "witnesses"},
               "invalid class group fields")
        d, forms = record["d"], record["forms"]
        _check(type(d) is int and d in DISCRIMINANTS, "unexpected discriminant")
        _check_forms(d, record["bound"], forms)
        h = len(forms)
        table, proofs = record["table"], record["witnesses"]
        _check(type(table) is list and len(table) == h and type(proofs) is list
               and len(proofs) == h, "invalid table height")
        for i, f in enumerate(forms):
            _check(_vector(table[i], h) and type(proofs[i]) is list
                   and len(proofs[i]) == h, "invalid table row")
            for j, g in enumerate(forms):
                k = table[i][j]
                _check(0 <= k < h, "class index out of range")
                _check_product(f, g, forms[k], proofs[i][j], d)
        _check_group(table, record["invariants"])
    except (KeyError, TypeError, IndexError, AttributeError) as error:
        raise ValueError("malformed form certificate") from error
