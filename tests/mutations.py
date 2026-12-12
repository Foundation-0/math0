"""Run isolated, single-edit source mutants against fixed positive and negative cases.

Only repository code is compiled. Certificate bytes are always parsed as data.
A syntax error, crashed mutant or missing mutation site fails the suite.
"""

from copy import deepcopy
import inspect
from pathlib import Path
import sys
from types import ModuleType

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from src import arithmetic, oracle, proofs

# Each entry names a unique source fragment and its alternative implementations.
SIEVE = {
    "mu[1] = phi[1] = 1": ("mu[1] = phi[1] = 0", "mu[1] = -1", "phi[1] = 1"),
    "range(2, n + 1)": ("range(2, n)", "range(3, n + 1)"),
    "1 << (k & 7)": ("1 << (7 - (k & 7))", "1 << (k & 3)", "0"),
    "mu[k] = -1": ("mu[k] = 1", "mu[k] = 0"),
    "phi[k] = k - 1": ("phi[k] = k", "phi[k] = k + 1"),
    "product > n": ("product >= n",),
    "k % p == 0": ("k % p != 0", "False", "True"),
    "p * phi[k]": ("(p - 1) * phi[k]", "phi[k]", "p * k"),
    "(p - 1) * phi[k]": ("p * phi[k]", "phi[k]", "p - 1"),
    "mu[product] = -mu[k]": ("mu[product] = mu[k]", "mu[product] = -1"),
    "sum(mu)": ("sum(mu[2:])", "sum(map(abs, mu))"),
    "sum(phi)": ("sum(phi[:-1])", "sum(phi[2:])"),
}

ARITHMETIC = {
    "isqrt(n) + 1": ("isqrt(n)",),
    "if d != q": ("if d == q", "if True"),
    "exponent = 0": ("exponent = 1",),
    "-mu if exponent == 1 else 0": ("mu if exponent == 1 else 0", "-mu", "0"),
    "phi -= phi // p": ("phi += phi // p", "phi -= p", "phi -= 1"),
    "sigma0 *= exponent + 1": ("sigma0 *= exponent", "sigma0 += exponent"),
    "(p ** (exponent + 1) - 1)": ("(p ** exponent - 1)", "(p ** (exponent + 1) + 1)"),
    "len(factors) == 1": ("len(factors) > 0", "False"),
    "mu_one += a.mu": ("mu_one -= a.mu", "mu_one += abs(a.mu)"),
    "phi_one += a.phi": ("phi_one += d", "phi_one -= a.phi"),
    "mu_id += a.mu * q": ("mu_id += a.mu * d", "mu_id += a.mu", "mu_id -= a.mu * q"),
    "a.sigma0 * b.mu": ("a.sigma1 * b.mu", "a.sigma0 * a.mu"),
    "a.sigma1 * b.mu": ("a.sigma0 * b.mu", "a.sigma1 * a.mu"),
    "Fraction(a.mu, d)": ("Fraction(a.mu, q)", "Fraction(a.mu, n)"),
    "product *= a.rad_pp": ("product += a.rad_pp", "product *= d"),
    "if gcd(d, q) == 1": ("if gcd(d, q) != 1", "if True"),
    "int(n == 1)": ("1", "0"),
    "pair != list(density.as_integer_ratio())": ("False",),
    "int.from_bytes(poly, \"little\")": ('int.from_bytes(poly, "big")',),
    "size = _values(n).phi + 1": ("size = _values(n).phi", "size = n + 1"),
    "sign = _values(n // d).mu": ("sign = _values(d).mu", "sign = -_values(n // d).mu"),
    "shift = 8 * d": ("shift = 7 * d", "shift = 8 * (d + 1)"),
    "value - (value << shift)": ("value + (value << shift)", "value - (value >> shift)"),
    "value + (value << shift)": ("value - (value << shift)", "value + (value >> shift)"),
    "shift *= 2": ("shift *= 3",),
    "value + bias": ("value - bias",),
    "(n // p) % p == 0": ("(n // p) % p != 0", "False", "True"),
    "max(1, (bound.bit_length() + 7) // 8)": ("1",),
    "bytes([127, 129])": ("bytes([129, 129])", "bytes([129, 127])"),
}

PROOFS = {
    "d = n - 1": ("d = n + 1",),
    "s = 0\n    while d": ("s = -1\n    while d",),
    "d //= 2": ("d //= 4 if d >= 4 else 2",),
    "x = pow(a, d, n)": ("x = pow(a, n - 1, n)", "x = pow(a, d + 1, n)"),
    "x == 1 or x == n - 1": ("x == 1", "x == n - 1", "x == 1 and x == n - 1"),
    "range(s - 1)": ("range(s - 2)", "range(0)"),
    "x * x % n": ("x * a % n", "x * x", "x * 2 % n"),
    "if x == n - 1:": ("if x == 1:", "if x != 1:"),
    "a % n == 0 or strong(n, a)": ("strong(n, a)", "a % n == 0 and strong(n, a)"),
    "all(a % n": ("any(a % n",),
    "BASES7 if bases == 7 else BASES12": ("BASES7[:1]", "BASES12[:4]"),
    "product.bit_length() - 53": ("product.bit_length() - 52", "product.bit_length() - 54"),
    "2 * low > step": ("2 * low >= step", "low > step"),
    "and high % 2": ("and not high % 2", "and False"),
    "if exponent & 1": ("if exponent & 2", "if exponent % 2 == 0"),
    "exponent >>= 1": ("exponent >>= 2",),
    "result = mul(result, a, n)": ("result = mul(result, result, n)",),
    "a = mul(a, a, n)": ("a = a * a % n",),
    "power = q **": ("power = q *", "power = q +"),
    "remainder == 0": ("True",),
    "previous + 1, n - 1": ("previous, n - 1",),
    "        _verify_pratt(proof)": ("        pass",),
    "x = pow(a, (n - 1) // q, n)": ("x = pow(a, n - 1, n)", "x = pow(a, q, n)"),
    "gcd(x - 1, n) == 1": ("x != 1", "gcd(x, n) == 1"),
    'x != 1, "non-primitive root"': ('True, "non-primitive root"',),
    'target == 1, "incomplete factorization"': ('True, "incomplete factorization"',),
    'pow(a, n - 1, n) == 1, "Pocklington': ('True, "Pocklington',),
    "pow(g, n - 1, n) == 1": ("True",),
    "known * residual == n - 1": ("True",),
    "n % divisor == 0": ("True",),
    "known**2 > n": ("True", "known**2 < n", "known > n"),
    "not strong(n, witness)": ("True",),
    '== units, "wrong unit count"': ('>= 1, "wrong unit count"',),
    "_integer(a) == base and strong(n, a)": ("strong(n, a)",),
    "exact == a * b % n": ("True",),
    "rounded == _rounded_mul": ("_rounded_mul",),
    "fermat == _fermat": ("_fermat",),
}


def rejected(function, *args):
    try:
        function(*args)
    except ValueError:
        return True
    return False


def sieve_test(module):
    for n in (1, 2, 49, 256, 997):
        if module.sieve(n) != oracle.sieve(n):
            return False
    return True


def arithmetic_test(module):
    # Most cyclotomic polynomials are reciprocal. Include asymmetric digits.
    if module._evaluate(bytes([127, 131, 130]), 1) != -1 + 3 * 256 + 2 * 256**2:
        return False
    for n in (1, 2, 4, 6, 12, 36, 105, 315, 10000):
        row = arithmetic._dirichlet(n)
        if module._dirichlet(n) != row or rejected(module.verify, row):
            return False
    if not rejected(module.verify, dict(row, density=[4, 10])):
        return False
    for n in (1, 2, 4, 6, 15, 105, 6545):
        try:
            if module.cyclotomic(n) != arithmetic.cyclotomic(n):
                return False
        except ValueError:
            return False
    return rejected(module._check_extension, 2, 2, bytes([192, 129]), bytes([77, 129]))


def forgeries(rows):
    prime, large, pock, _, small, carm = rows[:6]
    yield dict(prime, g=49)
    yield dict(prime, factors=prime["factors"][:-1])
    child = deepcopy(large)
    child["factors"][-1]["proof"]["g"] = 49
    yield child
    yield dict(proofs.pratt(7), factors=[dict(e=2, proof=proofs.pratt(2))])
    yield dict(proofs.pratt(5), factors=[dict(e=1, proof=proofs.pratt(2))] * 2)
    yield dict(kind="pratt", n=9, g=2, factors=[dict(e=3, proof=proofs.pratt(2))])
    yield dict(pock, R=pock["R"] + 1)
    yield dict(small, divisor=11)
    for witness in (2, 27):
        bad = deepcopy(small)
        bad["factors"][0]["a"] = witness
        yield bad
    bad = dict(small, kind="pocklington")
    del bad["divisor"]
    yield bad
    yield dict(carm, units=1)
    yield dict(carm, witness=560)
    yield dict(rows[12], passes=[4])
    for field in ("rounded", "exact", "fermat"):
        yield dict(rows[-1], **{field: 0})


VALID = list(proofs.records())
INVALID = list(forgeries(VALID))


def proof_test(module):
    for n in (*range(2, 100), *oracle.CHALLENGES):
        for a in (2, 3, 7, 11):
            if module.strong(n, a) != proofs.strong(n, a):
                return False
        for count in (7, 12):
            if module.is_prime64(n, count) != proofs.is_prime64(n, count):
                return False
    for k in range(1, 16):
        p = (1 << 54) + k
        if module._rounded_mul(p, 1, 97) != int(float(p)) % 97:
            return False
    return (all(not rejected(module.verify, row) for row in VALID)
            and all(rejected(module.verify, row) for row in INVALID))


def run(module, changes, test):
    if not test(module):
        raise RuntimeError(f"unmodified {module.__name__} failed")
    source = inspect.getsource(module)
    killed = 0
    for site, replacements in changes.items():
        if source.count(site) != 1 or len(set(replacements)) != len(replacements):
            raise RuntimeError(f"ambiguous mutation at {site!r}")
        for replacement in replacements:
            mutant = ModuleType(module.__name__)
            code = compile(source.replace(site, replacement), module.__file__, "exec")
            exec(code, vars(mutant))
            if test(mutant):
                raise RuntimeError(f"survived in {module.__name__}: {site!r} -> {replacement!r}")
            killed += 1
    return killed


if __name__ == "__main__":
    counts = [run(oracle, SIEVE, sieve_test), run(arithmetic, ARITHMETIC, arithmetic_test),
              run(proofs, PROOFS, proof_test)]
    total = sum(counts)
    if total < 100:
        raise RuntimeError("insufficient mutations")
    print(f"Source mutants killed {total}/{total} (sieve {counts[0]}, "
          f"arithmetic {counts[1]}, proofs {counts[2]})")
