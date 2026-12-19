"""Check the JSONL certificates without importing either producer."""

import argparse
import json
import runpy
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations
from math import factorial, prod
from pathlib import Path

DATA = Path(__file__).resolve().parent / "data"
FILES = ("barrier.jsonl", "methods.jsonl", "stiff.jsonl", "trees.jsonl")


class Rejected(ValueError):
    """A structural requirement or an exact identity failed."""


def require(test, label):
    if not test:
        raise Rejected(label)


def canonical(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":"))


def load(directory):
    contents = {key: (directory / key).read_bytes() for key in FILES}
    manifest = "".join(f"{sha256(blob).hexdigest()}  data/{key}\n"
                       for key, blob in contents.items())
    require(manifest.encode() == (directory.parent / "SHA256SUMS").read_bytes(),
            "manifest mismatch")
    require(sorted(p.name for p in directory.iterdir()) == list(FILES), "file set")
    records = {}
    for key, blob in contents.items():
        rows = [json.loads(line) for line in blob.splitlines()]
        require(blob == "".join(canonical(r) + "\n" for r in rows).encode(), "canonical JSONL")
        records[key] = rows
    return records


@dataclass(frozen=True)
class Surd:
    """a + b sqrt(3), used only when b is nonzero. Products may become rational."""
    a: F
    b: F

    def __add__(self, other):
        if isinstance(other, Surd):
            return field(self.a + other.a, self.b + other.b)
        return field(self.a + other, self.b)

    __radd__ = __add__

    def __neg__(self):
        return Surd(-self.a, -self.b)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        if isinstance(other, Surd):
            return field(self.a * other.a + 3 * self.b * other.b,
                         self.a * other.b + self.b * other.a)
        return field(self.a * other, self.b * other)

    __rmul__ = __mul__


def field(a, b):
    return Surd(a, b) if b else a


def encode(x):
    return [str(x.a), str(x.b)] if isinstance(x, Surd) else str(x)


def number(value):
    if isinstance(value, list):
        require(len(value) == 2 and all(type(v) is str for v in value), "surd form")
        x = field(*map(F, value))
    else:
        require(type(value) is str, "rational form")
        x = F(value)
    require(encode(x) == value, "noncanonical field element")
    return x


def parse(code):
    """Sort sibling encodings and multiply subtree sizes and multiplicities."""
    stack = []
    for symbol in code:
        if symbol == "(":
            stack.append([])
            continue
        children = stack.pop()
        forms = sorted(child[0] for child in children)
        size = 1 + sum(child[1] for child in children)
        gamma = size * prod(child[2] for child in children)
        sigma = prod(child[3] for child in children)
        sigma *= prod(factorial(k) for k in Counter(forms).values())
        node = ("(" + "".join(forms) + ")", size, gamma, sigma)
        if not stack:
            return node
        stack[-1].append(node)
    raise Rejected("malformed tree")


def trees():
    # Every tree has a leaf. Insert one just before a parent's closing bracket.
    layer = {"()"}
    for n, expected in enumerate((1, 1, 2, 4, 9, 20), 1):
        require(len(layer) == expected, f"order {n} tree count")
        for form in sorted(layer):
            code, size, gamma, sigma = parse(form)
            require(size == n, "subtree size")
            yield dict(tree=code, order=size, gamma=gamma, sigma=sigma)
        if n < 6:
            layer = {parse(t[:i] + "()" + t[i:])[0]
                     for t in layer for i, ch in enumerate(t) if ch == ")"}


def weight(code, A, b):
    """Sum products over all nonzero stage labellings of the vertices."""
    parents, path = [], []
    for symbol in code:
        if symbol == "(":
            parents.append(path[-1] if path else -1)
            path.append(len(parents) - 1)
        else:
            path.pop()
    labels = [0] * len(parents)

    def visit(i, product):
        if i == len(parents):
            return product
        row = b if i == 0 else A[labels[parents[i]]]
        total = F(0)
        for label, edge in enumerate(row):
            if edge:
                labels[i] = label
                total += visit(i + 1, product * edge)
        return total

    return visit(0, F(1))


# Polynomials have increasing coefficient order. Keep one coefficient for zero.
def trim(a):
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def add(a, b, sign=1):
    result = list(a) + [F(0)] * max(0, len(b) - len(a))
    for i, x in enumerate(b):
        result[i] += sign * x
    return trim(result)


def mul(a, b):
    result = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            result[i + j] += x * y
    return trim(result)


def evaluate(a, x):
    value = F(0)
    for c in reversed(a):
        value = value * x + c
    return value


def determinant(entries):
    """Laplace expansion on the last row of each column subset."""
    minors = {(): [F(1)]}
    for i, row in enumerate(entries):
        current = {}
        for columns in combinations(range(len(entries)), i + 1):
            result = [F(0)]
            for k, j in enumerate(columns):
                subdet = minors[columns[:k] + columns[k + 1:]]
                result = add(result, mul(row[j], subdet), (-1) ** (i + k))
            current[columns] = result
        minors = current
    return minors[tuple(range(len(entries)))]


def det_pencil(A, shift):
    return determinant([[[F(i == j), shift[j] - a] for j, a in enumerate(row)]
                        for i, row in enumerate(A)])


def components(coeffs):
    """Real and imaginary parts of the polynomial at ih, in powers of h."""
    re, im = [F(0)] * len(coeffs), [F(0)] * len(coeffs)
    for j, v in enumerate(coeffs):
        (re if j % 2 == 0 else im)[j] = v * (-1) ** (j // 2)
    return trim(re), trim(im)


def norm2(v):
    u, w = components(v)
    return add(mul(u, u), mul(w, w))


def rotation(P, Q):
    # R(hJ) = (u I + v J) / d, J^2 = -I. No sampling in this proof.
    a, b = components(P)
    c, d = components(Q)
    u = add(mul(a, c), mul(b, d))
    v = add(mul(b, c), mul(a, d), -1)
    den = norm2(Q)
    require(den[0] == 1 and all(x >= 0 for x in den) and not any(den[1::2]),
            "positive oscillator denominator")
    require(add(mul(u, u), mul(v, v)) == mul(den, den), "polynomial energy identity")
    for h in (F(-3, 2), F(0), F(2, 7), F(4), F(1000)):
        x, y, w = (evaluate(poly, h) for poly in (u, v, den))
        q, p = F(7, 3), F(-2, 5)
        energy = q*q + p*p
        for _ in range(16):
            q, p = (x*q + y*p) / w, (x*p - y*q) / w
            require(q*q + p*p == energy, "oscillator drift")


def is_psd(M):
    """All principal minors, including non-leading and singular cases."""
    for n in range(1, len(M) + 1):
        for ix in combinations(range(len(M)), n):
            D = determinant([[[M[i][j]] for j in ix] for i in ix])
            if D[0] < 0:
                return False
    return True


def fractions(text):
    return list(map(F, text.split()))


# Independent coefficient anchors. Each explicit row omits the diagonal and above.
DP_ROWS = ("1/5", "3/40 9/40", "44/45 -56/15 32/9",
           "19372/6561 -25360/2187 64448/6561 -212/729",
           "9017/3168 -355/33 46732/5247 49/176 -5103/18656",
           "35/384 0 500/1113 125/192 -2187/6784 11/84")
EXPLICIT = {
    "forward_euler": (1, (), "1"),
    "explicit_midpoint": (2, ("1/2",), "0 1"),
    "heun2": (2, ("1",), "1/2 1/2"),
    "kutta3": (3, ("1/2", "-1 2"), "1/6 2/3 1/6"),
    "heun3": (3, ("1/3", "0 2/3"), "1/4 0 3/4"),
    "rk4": (4, ("1/2", "0 1/2", "0 0 1"), "1/6 1/3 1/3 1/6"),
    "rk4_38": (4, ("1/3", "-1/3 1", "1 -1 1"), "1/8 3/8 3/8 1/8"),
    "dopri5": (5, DP_ROWS, DP_ROWS[-1] + " 0"),
    "dopri4": (4, DP_ROWS, "5179/57600 0 7571/16695 393/640 -92097/339200 187/2100 1/40"),
}
COLLOCATION = {
    "backward_euler": (1, fractions("1")),
    "implicit_midpoint": (2, fractions("1/2")),
    "trapezoidal": (2, fractions("0 1")),
    "radau_iia2": (3, fractions("1/3 1")),
    "lobatto_iiia3": (4, fractions("0 1/2 1")),
    "gauss2": (4, [Surd(F(1, 2), F(k, 6)) for k in (-1, 1)]),
}
METHODS = {**EXPLICIT, **COLLOCATION}
SYMPLECTIC = {"implicit_midpoint", "gauss2"}
L_STABLE = {"backward_euler", "radau_iia2"}


def tableau(name, row):
    require(all(isinstance(row[k], list) for k in ("A", "b", "c"))
            and all(isinstance(r, list) for r in row["A"]), "tableau array types")
    A = [list(map(number, r)) for r in row["A"]]
    b, c = (list(map(number, row[key])) for key in ("b", "c"))
    s = len(b)
    require(len(A) == len(c) == s and all(len(r) == s for r in A), "dimensions")
    require(sum(b) == 1 and [sum(r) for r in A] == c, "consistency")
    if name in EXPLICIT:
        _, rows, weights = EXPLICIT[name]
        require(b == fractions(weights), "explicit weights")
        require(all(r[:i] == fractions(spec) and not any(r[i:])
                    for i, (r, spec) in enumerate(zip(A, ("", *rows), strict=True))),
                "explicit coefficients")
    else:
        require(c == COLLOCATION[name][1], "nodes")
        # Distinct nodes make these monomial integration systems nonsingular.
        for weights, end in zip(A + [b], c + [F(1)], strict=True):
            for k in range(s):
                moment = sum(w * prod([x] * k) for w, x in zip(weights, c, strict=True))
                require((k + 1) * moment == prod([end] * (k + 1)), "collocation moment")
    return A, b, c


def check_weights(row, A, b, catalogue):
    order = row["p"]
    equal = failures = 0
    actual = {}
    for t in catalogue:
        if t["order"] > order + 1:
            break
        w = weight(t["tree"], A, b)
        actual[t["tree"]] = encode(w)
        residual = w - F(1, t["gamma"])
        if t["order"] <= order:
            require(residual == 0, f"order condition {t['tree']}")
            equal += 1
        elif residual != 0:
            failures += 1
    require(failures > 0, "next order needs a nonzero residual")
    require(row["phi"] == actual, "elementary weights")
    return equal, len(actual) - equal, failures


def pade(m, n):
    def side(k, sign):
        return [sign**j * F(factorial(m+n-j) * factorial(k),
                            factorial(m+n) * factorial(k-j) * factorial(j))
                for j in range(k + 1)]
    return side(m, 1), side(n, -1)


def check_linear(name, row, A, b):
    P, Q = det_pencil(A, b), det_pencil(A, [F(0)] * len(b))
    require(all(type(x) is F for x in P + Q), "rational determinants")
    require(row["P"] == list(map(str, P)) and row["Q"] == list(map(str, Q)),
            "determinant ratio")
    p = row["p"]
    series = []
    for k in range(p + 1):
        c = P[k] if k < len(P) else F(0)
        c -= sum(Q[j] * series[k-j] for j in range(1, min(k+1, len(Q))))
        require(c == F(1, factorial(k)), "Taylor coefficient")
        series.append(c)
    m, n = len(P) - 1, len(Q) - 1
    if name in ("dopri5", "dopri4"):
        require(m > p and n == 0 and (P, Q) != pade(m, n), "non-Pade polynomial")
    else:
        require(m + n == p and (P, Q) == pade(m, n), "Pade formula")

    E = add(norm2(Q), norm2(P), -1)
    require(not any(E[1::2]) and row["E"] == list(map(str, E[::2])), "axis polynomial")
    if name in EXPLICIT:
        require(Q == [1] and 1 <= m <= len(b) and P[1] == 1 and P[-1] != 0,
                "explicit polynomial")
        # Exact finite witness from domination of all lower powers.
        x = 1 + (1 + sum(map(abs, P[:-1]))) // abs(P[-1])
        require(abs(evaluate(P, -x)) > 1 and row["limit"] is None, "unbounded")
    else:
        require(m <= n and all(v >= 0 for v in E), "imaginary-axis bound")
        # For degree one or two, positivity of every coefficient of Q(-z)
        # is equivalent to Hurwitz stability after normalization at zero.
        require(n in (1, 2) and all(v * (-1)**j > 0 for j, v in enumerate(Q)),
                "Hurwitz criterion")
        limit = P[-1] / Q[-1] if n == m else F(0)
        require(row["limit"] == str(limit) and abs(limit) <= 1 and
                (limit == 0) == (name in L_STABLE), "stiff limit")
        if name in ("implicit_midpoint", "trapezoidal"):
            require(limit == -1 and E == [0], "limiting sign alternation")
    return P, Q


def check_geometric(name, row, A, b, P, Q):
    s = len(A)
    BA = [[bi * v for v in r] for bi, r in zip(b, A, strict=True)]
    M = [[BA[i][j] + BA[j][i] - bi*bj for j, bj in enumerate(b)]
         for i, bi in enumerate(b)]
    require(row["M"] == [list(map(encode, r)) for r in M], "M matrix")
    zero = all(v == 0 for r in M for v in r)
    require(zero == (name in SYMPLECTIC), "symplecticity")
    if zero:
        rotation(P, Q)
    if name in EXPLICIT:
        require(all(M[i][i] == -bi**2 for i, bi in enumerate(b)) and
                any(M[i][i] < 0 for i in range(s)), "explicit diagonal")
    algebraic = min(b) >= 0 and is_psd(M)
    require(algebraic == (name in SYMPLECTIC | L_STABLE), "algebraic stability")
    if name in ("trapezoidal", "lobatto_iiia3"):
        # y' = -18 max(y, 0), h=1, y0=1, exact comparison with y0=0.
        slopes = [F(-18)] + [F(0)] * (s - 1)
        stages = [1 + sum(a*f for a, f in zip(r, slopes)) for r in A]
        require(slopes == [-18 * max(y, 0) for y in stages],
                "dissipative stage equations")
        require(abs(1 + sum(w*f for w, f in zip(b, slopes))) > 1, "B instability")


def method(row, name, catalogue):
    require(set(row) == set("name p A b c phi P Q E M limit".split()), "method fields")
    require(row["name"] == name and type(row["p"]) is int and row["p"] == METHODS[name][0],
            "name or order")
    A, b, _ = tableau(name, row)
    counts = check_weights(row, A, b, catalogue)
    P, Q = check_linear(name, row, A, b)
    check_geometric(name, row, A, b, P, Q)
    return (P, Q), counts


def explicit_witnesses(functions):
    fe, rk = functions["forward_euler"][0], functions["rk4"][0]
    require(evaluate(fe, -3) == -2 and evaluate(rk, -3) == F(11, 8), "z=-3")
    poly = [24 * (-1)**i * c for i, c in enumerate(rk)]
    # 24 R(-x) = (x^2 - 2x)^2 + 8(x - 3/2)^2 + 6.
    square = [0, -2, 1]
    require(poly == add(mul(square, square), [24, -24, 8]), "positive RK4")
    cubic = poly[1:]
    derivative = [i * a for i, a in enumerate(cubic) if i]
    require(derivative == [12, -8, 3] and 8**2 < 4 * 12 * 3, "strict increase")
    lo, hi = F("2.785293563405"), F("2.785293563406")
    require(evaluate(cubic, lo) < 0 < evaluate(cubic, hi), "unique RK4 endpoint")


def dahlquist():
    # a_n = 1/(2n+1). The successive-ratio gap has constant numerator 4.
    require(add(mul([-1, 2], [-1, 2]), mul([1, 2], [-3, 2]), -1) == [4],
            "strict log convexity")
    # Exact regression cases for the general induction in docs/dahlquist.md.
    a = [F(1, 2*n + 1) for n in range(33)]
    inverse = [F(1)]
    for n in range(1, len(a)):
        inverse.append(-sum(inverse[j]*a[n-j] for j in range(n)))
        require(inverse[n] < 0 and sum(inverse) > 0, "reciprocal signs")
    require(mul(a, inverse)[:len(a)] == [1] + [0]*32, "reciprocal series")

    # z(w) = log(1+w) - log(1-w) must agree through w^3 at order >= 3.
    plus = [F((-1)**(k+1), k) for k in (1, 2, 3)]
    minus = [F(-1, k) for k in (1, 2, 3)]
    first, second, third = add(plus, minus, -1)
    require(first == 2 and second == 0 and third == F(2, 3) > 0,
            "positive cubic contradicts the half-plane Schwarz-Pick bound")
    # Trapezoidal: 2(zeta-1)/(zeta+1) exactly saturates f(w) <= 2w.
    a, b = [1, 1], [1, -1]
    require(mul([2], add(a, b, -1)) == mul([0, first], add(a, b)), "sharpness")


def binary32(x):
    """Round an exact rational to nearest, ties to even. Return bits and value."""
    sign = (1 << 31) if x < 0 else 0
    x = abs(x)
    if not x:
        return sign, F(0)
    exponent = x.numerator.bit_length() - x.denominator.bit_length()
    exponent -= x < F(2)**exponent
    exponent = max(-126, exponent)
    scaled = x / F(2)**(exponent - 23)
    mantissa, remainder = divmod(scaled.numerator, scaled.denominator)
    twice = 2 * remainder
    mantissa += twice > scaled.denominator or (twice == scaled.denominator and mantissa % 2)
    if mantissa == 1 << 24:
        exponent += 1
        mantissa //= 2
    if exponent > 127:
        return sign | 0x7f800000, None
    bits = sign | (((exponent + 126) << 23) + mantissa)
    value = mantissa * F(2)**(exponent - 23)
    return bits, -value if sign else value


def stiff(functions):
    for z in (-1000, -2000):
        for name in ("forward_euler", "implicit_midpoint", "trapezoidal", "radau_iia2"):
            P, Q = functions[name]
            r = evaluate(P, z) / evaluate(Q, z)
            if name == "trapezoidal":
                require(r == (F(-499, 501) if z == -1000 else F(-999, 1001)), "trapezoid")
            if name == "radau_iia2":
                require((abs(r) < F(1, 1000)) == (z == -2000), "Radau damping threshold")
            bits, scale = binary32(r)
            word, state = binary32(F(1))
            trajectory = [f"{word:08x}"]
            for _ in range(13):
                if state is None:
                    word ^= bits & (1 << 31)  # signed infinity times a nonzero factor
                else:
                    word, state = binary32(state * scale)
                trajectory.append(f"{word:08x}")
            require((state is None) == (name == "forward_euler"), "overflow witness")
            yield dict(name=name, z=z, r=str(r), bits=f"{bits:08x}", trajectory=trajectory)


def check_stiff(rows, functions):
    require(canonical(rows) == canonical(list(stiff(functions))), "binary32 trajectories")


def verify(records):
    catalogue = list(trees())
    require(canonical(records["trees.jsonl"]) == canonical(catalogue), "tree catalogue")
    rows = records["methods.jsonl"]
    require(len(rows) == len(METHODS), "method count")
    functions, counts = {}, []
    for row, name in zip(rows, METHODS, strict=True):
        functions[name], count = method(row, name, catalogue)
        counts.append(count)
    explicit_witnesses(functions)
    dahlquist()
    check_stiff(records["stiff.jsonl"], functions)
    replay = runpy.run_path(str(Path(__file__).with_name("replay.py")))["replay"]
    replay(records["barrier.jsonl"])
    return tuple(map(sum, zip(*counts)))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", type=Path, default=DATA)
    totals = verify(load(parser.parse_args().data))
    print(f"PASS methods={len(METHODS)} trees=37 order_equalities={totals[0]}"
          f" next_order={totals[1]} nonzero={totals[2]}"
          " A=6 L=2 algebraically_stable=4 symplectic=2 oscillator_drift=0 binary32=8")
