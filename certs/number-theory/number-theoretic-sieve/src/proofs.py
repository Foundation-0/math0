"""Construct and check bounded integer primality and obstruction certificates."""

from math import gcd, isqrt, prod

BASES7 = (2, 325, 9375, 28178, 450775, 9780504, 1795265022)
BASES12 = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
PRIME64 = (1 << 64) - (1 << 32) + 1
PRIME128 = 123 * (1 << 57) * PRIME64 + 1
CARMICHAEL = (561, 1105, 1729, 2465, 2821, 6601, 8911)
PSEUDOPRIMES = (2047, 1373653, 25326001, 3215031751)


def _require(condition, message):
    if not condition:
        raise ValueError(message)


def _integer(value, low=0, high=(1 << 128) - 1):
    _require(type(value) is int and low <= value <= high, "integer out of range")
    return value


def _fields(obj, *names):
    _require(type(obj) is dict and obj.keys() == set(names), "incorrect fields")


def strong(n, a):
    """Test a single base. A non-unit base cannot pass."""
    _integer(n)
    _integer(a)
    if n < 3 or n % 2 == 0:
        return n == 2 and a % 2 == 1
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    x = pow(a, d, n)
    if x == 1 or x == n - 1:
        return True
    for _ in range(s - 1):
        x = x * x % n
        if x == n - 1:
            return True
    return False


def is_prime64(n, bases=7):
    """Deterministic Miller–Rabin for unsigned 64-bit integers only."""
    _integer(n, 0, (1 << 64) - 1)
    _require(type(bases) is int and bases in (7, 12), "unsupported base count")
    if n < 3 or n % 2 == 0:
        return n == 2
    # A fixed base may itself be a multiple of a small prime.
    return all(a % n == 0 or strong(n, a) for a in (BASES7 if bases == 7 else BASES12))


def _float_mul(a, b, n):
    return int((float(a) * float(b)) % float(n))


def _rounded_mul(a, b, n):
    """Independent integer model of rounding the product to 53 significant bits."""
    product = a * b
    step = 1 << max(0, product.bit_length() - 53)
    high, low = divmod(product, step)
    if 2 * low > step or (2 * low == step and high % 2):
        high += 1
    return high * step % n


def _fermat(a, n, mul):
    result = 1
    exponent = n - 1
    while exponent:
        if exponent & 1:
            result = mul(result, a, n)
        exponent >>= 1
        if exponent:
            a = mul(a, a, n)
    return result


def _trial(n):
    """Factor the small inputs used here, allowing one known large factor."""
    for q in range(2, 65538):
        if q * q > n:
            break
        if n % q == 0:
            e = 0
            while n % q == 0:
                e += 1
                n //= q
            yield q, e
    if n > 1:
        _require(n < 65538**2 or n == PRIME64, "unsupported residual factor")
        yield n, 1


def pratt(n, g=None):
    """Construct a tree for smooth n−1 using a bounded generator search."""
    _integer(n, 2)
    if n == 2:
        _require(g is None or _integer(g, 1, 1) == 1, "bad leaf")
        return dict(kind="pratt", n=2, g=1, factors=[])
    factors = [dict(e=e, proof=pratt(q)) for q, e in _trial(n - 1)]
    candidates = range(2, min(n, 256)) if g is None else [_integer(g, 2, n - 1)]
    for root in candidates:
        if pow(root, n - 1, n) == 1 and all(
            pow(root, (n - 1) // f["proof"]["n"], n) != 1 for f in factors
        ):
            return dict(kind="pratt", n=n, g=root, factors=factors)
    raise ValueError("no primitive root found")


def _pocklington(known, residual):
    n = known * residual + 1
    factors = []
    for q, e in _trial(known):
        a = next(a for a in range(2, 256) if pow(a, n - 1, n) == 1
                 and gcd(pow(a, (n - 1) // q, n) - 1, n) == 1)
        factors.append(dict(e=e, proof=pratt(q), a=a))
    return dict(kind="pocklington", n=n, F=known, R=residual, factors=factors)


def records():
    """Generate the public examples without reading the stored certificates."""
    yield pratt(PRIME64)
    yield pratt(PRIME128)
    yield _pocklington(3 * (1 << 32), 1431655709)
    yield _pocklington(PRIME64, PRIME64 - 3)
    yield dict(kind="insufficient", n=247, F=6, R=41, divisor=13,
               factors=[dict(e=1, proof=pratt(q), a=69) for q in (2, 3)])
    for n in CARMICHAEL:
        primes = [q for q, _ in _trial(n)]
        yield dict(kind="carmichael", n=n, primes=primes,
                   units=prod(q - 1 for q in primes), witness=2)
    for count, n in enumerate(PSEUDOPRIMES, start=1):
        yield dict(kind="pseudoprime", n=n, primes=[q for q, _ in _trial(n)],
                   passes=list(BASES12[:count]), witness=BASES12[count])
    n = 94906373
    g = n - 2
    yield dict(kind="binary64", n=n, proof=pratt(n, g), a=g, b=g,
               exact=g * g % n, rounded=_float_mul(g, g, n),
               fermat=_fermat(g, n, _float_mul))


def _verify_factors(record, target, partial):
    """Consume each prime power once and verify its child before trusting it."""
    n = record["n"]
    factors = record["factors"]
    _require(type(factors) is list and 1 <= len(factors) <= 127, "factor count")
    previous = 1
    for factor in factors:
        if partial:
            _fields(factor, "proof", "e", "a")
            a = _integer(factor["a"], 2, n - 1)
            _require(pow(a, n - 1, n) == 1, "Pocklington Fermat test")
        else:
            _fields(factor, "proof", "e")
            a = record["g"]
        proof = factor["proof"]
        _require(type(proof) is dict, "missing subtree")
        q = _integer(proof.get("n"), previous + 1, n - 1)
        power = q ** _integer(factor["e"], 1, 127)
        target, remainder = divmod(target, power)
        _require(remainder == 0, "invalid prime power")
        previous = q
        _verify_pratt(proof)
        x = pow(a, (n - 1) // q, n)
        if partial:
            _require(gcd(x - 1, n) == 1, "Pocklington gcd")
        else:
            _require(x != 1, "non-primitive root")
    _require(target == 1, "incomplete factorization")


def _verify_pratt(record):
    _fields(record, "kind", "n", "g", "factors")
    _require(record["kind"] == "pratt", "expected Pratt proof")
    n = _integer(record["n"], 2)
    g = _integer(record["g"], 1, n - 1)
    if n == 2:
        _require(record["factors"] == [], "invalid Pratt leaf")
        return
    _require(n % 2 and g > 1 and pow(g, n - 1, n) == 1, "Pratt Fermat test")
    _verify_factors(record, n - 1, False)


def _verify_pocklington(record):
    insufficient = record["kind"] == "insufficient"
    extra = ("divisor",) if insufficient else ()
    _fields(record, "kind", "n", "F", "R", "factors", *extra)
    n = record["n"]
    known = _integer(record["F"], 2, n - 1)
    residual = _integer(record["R"], 2, n - 1)
    _require(n % 2 and known * residual == n - 1, "bad decomposition")
    _verify_factors(record, known, True)
    if insufficient:
        divisor = _integer(record["divisor"], 2, n - 1)
        _require(known**2 <= n and n % divisor == 0, "no insufficient-F obstruction")
    else:
        _require(known**2 > n, "insufficient F")


def _verify_composite(record):
    carmichael = record["kind"] == "carmichael"
    _fields(record, "kind", "n", "primes", "witness", "units" if carmichael else "passes")
    n = _integer(record["n"], 3, 10000 if carmichael else (1 << 64) - 1)
    primes = record["primes"]
    _require(type(primes) is list and 2 <= len(primes) <= 64, "factor count")
    previous = 2
    for q in primes:
        _integer(q, previous + 1, 65537)
        _require(all(q % d for d in range(2, isqrt(q) + 1)), "composite factor")
        previous = q
    _require(prod(primes) == n, "invalid square-free decomposition")
    witness = _integer(record["witness"], 2, n - 1)
    _require(gcd(witness, n) == 1 and not strong(n, witness), "invalid strong witness")
    if carmichael:
        _require(all((n - 1) % (q - 1) == 0 for q in primes), "Korselt divisibility")
        units = 0
        for a in range(1, n):
            if gcd(a, n) == 1:
                _require(pow(a, n - 1, n) == 1, "Fermat obstruction")
                units += 1
        _require(_integer(record["units"], 1, n - 1) == units, "wrong unit count")
    else:
        passes = record["passes"]
        _require(type(passes) is list and 1 <= len(passes) < len(BASES12), "base count")
        for a, base in zip(passes, BASES12):
            _require(_integer(a) == base and strong(n, a), "failed strong pseudoprime")
        _require(witness == BASES12[len(passes)], "invalid first rejecting base")
    _require(not is_prime64(n, 7) and not is_prime64(n, 12), "composite accepted")


def _verify_binary64(record):
    _fields(record, "kind", "n", "proof", "a", "b", "exact", "rounded", "fermat")
    n = _integer(record["n"], 3, (1 << 53) - 1)
    proof = record["proof"]
    _verify_pratt(proof)
    a, b, exact, rounded, fermat = (
        _integer(record[key], 0, n - 1) for key in ("a", "b", "exact", "rounded", "fermat")
    )
    _require(n == proof["n"] and a == b == proof["g"], "unrelated Pratt witness")
    _require(exact == a * b % n and exact != rounded, "no residue drift")
    _require(rounded == _rounded_mul(a, b, n) == _float_mul(a, b, n), "wrong rounding")
    _require(fermat == _fermat(a, n, _rounded_mul) == _fermat(a, n, _float_mul)
             and fermat != 1, "no false rejection")


def verify(record):
    """Verify one proof or obstruction. Malformed and false claims raise ValueError."""
    _require(type(record) is dict, "expected a record")
    _integer(record.get("n"), 2)
    kind = record.get("kind")
    if kind == "pratt":
        _verify_pratt(record)
    elif kind in ("pocklington", "insufficient"):
        _verify_pocklington(record)
    elif kind in ("carmichael", "pseudoprime"):
        _verify_composite(record)
    elif kind == "binary64":
        _verify_binary64(record)
    else:
        raise ValueError("unknown kind")
