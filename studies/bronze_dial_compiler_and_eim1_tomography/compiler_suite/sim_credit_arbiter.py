#!/usr/bin/env python3
"""Step 7: cycle-accurate golden model of sturmian_credit_arbiter.sv, plus a width-accurate evaluation of its assign expressions."""
import itertools, math, os, re, sys
from collections import Counter
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from suite_common import LCG, Checks, cdiv, need, refuses


class CreditArbiter:
    """Golden model: integers only, no bit widths."""

    def __init__(self, p, q):
        need(p >= 1 and q >= 1, "shares must be >= 1")
        self.p, self.m, self.acc = p, p + q, 0

    def step(self, a, b):
        if not (a and b):
            return int(a), int(b)
        self.acc += self.p
        win = self.acc >= self.m
        self.acc -= self.m * win
        return int(win), int(not win)


class RtlExpressions:
    """Evaluates the module's own `assign` lines, masking every result to its declared width. Not a SystemVerilog simulator:
    no event queue, reset, X values or elaboration. It guards against drift between the .sv file and the golden model."""

    def __init__(self, text, p, q):
        text = re.sub(r"//.*", "", text)
        self.env = {"P": p, "Q": q, "M": p + q, "acc": 0}
        self.W = (2 * (p + q) - 1).bit_length()              # $clog2(2M)
        need("localparam int unsigned M = P + Q" in text and "W = $clog2(2 * M)" in text and "acc <= acc_next" in text, "module structure changed")
        width = {}
        for vec, names in re.findall(r"logic\s*(\[W-1:0\])?\s*([\w\s,]+?)[;\n)]", text):
            width.update({n.strip(): self.W if vec else 1 for n in names.split(",") if n.strip()})
        self.code = []
        for lhs, rhs in re.findall(r"assign\s+(\w+)\s*=\s*([^;]+);", text):
            need(lhs in width, f"undeclared {lhs}")
            self.code.append((lhs, compile(self._py(rhs), "sv", "eval"), (1 << width[lhs]) - 1))
        need([x[0] for x in self.code] == ["both", "sum", "a_wins", "gnt_a", "gnt_b", "sum_wrap", "charged", "acc_next"], "assign list changed")

    def _py(self, e):
        e = re.sub(r"W'\((\w+)\)", rf"(\1 & {(1 << self.W) - 1})", e)
        e = re.sub(r"~(\w+)", r"(1 ^ \1)", e)                # only 1-bit names are inverted in this module
        return re.sub(r"^(\w+) \? (\w+) : (\w+)$", r"\2 if \1 else \3", e)

    def step(self, a, b):
        v = self.env
        v["req_a"], v["req_b"] = int(a), int(b)
        for name, code, mask in self.code:
            v[name] = int(eval(code, {"__builtins__": {}}, v)) & mask
        v["acc"] = v["acc_next"]
        return v["gnt_a"], v["gnt_b"]


def service_error(word, p, m):
    """Range of (service - fair share) over all prefixes including the empty one, in slots."""
    s, q = 0, [0]
    for x in word:
        s += m * x - p
        q.append(s)
    return Fr(max(q) - min(q), m)


def selftest():
    ck = Checks("STEP 7 sturmian credit arbiter: golden model; the SystemVerilog was NOT run in an SV simulator")
    arb = CreditArbiter(8, 5)
    word = [arb.step(1, 1)[0] for _ in range(13)]
    err = Counter(service_error([int(i in c) for i in range(13)], 8, 13) for c in itertools.combinations(range(13), 8))
    ck("A1 8:5 service error is 12/13 of a slot, the least of all 1,287 frames", service_error(word, 8, 13) == Fr(12, 13) == min(err) and sum(err.values()) == 1287,
       "".join("BA"[x] for x in word) + f"; block 8+5 gives {service_error([1] * 8 + [0] * 5, 8, 13)}")
    ratios = [(p, m - p) for m in range(2, 41) for p in range(1, m)]
    ok = True
    for p, q in ratios:
        g = math.gcd(p, q)
        a, m = CreditArbiter(p, q), (p + q) // g
        z = [a.step(1, 1)[0] for _ in range(3 * m)]
        gaps = [j - i for i, j in itertools.pairwise([k for k, x in enumerate(z) if x])]
        ok &= service_error(z, p // g, m) == Fr(m - 1, m) and sum(z) == 3 * p // g and max(gaps) == cdiv(m, p // g)
    ck("A2 every ratio: error (m-1)/m < 1 with m = (P+Q)/gcd, exact share, longest wait ceil(m/p)", ok, f"{len(ratios)} ratios with P+Q <= 40, reduced or not")
    with open(os.path.join(HERE, "sturmian_credit_arbiter.sv"), encoding="utf8") as f:
        text = f.read()
    g, slots, waste, idle, both = LCG(6), 0, 0, 0, []
    for p, q in ratios + [(8, 5), (1, 1000), (1000, 1), (610, 377)]:
        gold, rtl = CreditArbiter(p, q), RtlExpressions(text, p, q)
        for _ in range(3 * (p + q) if p + q <= 40 else 4000):
            a, b = int(g(10) < 8), int(g(10) < 8)
            x = gold.step(a, b)
            if rtl.step(a, b) != x or rtl.env["acc"] != gold.acc:
                ck("A3 RTL expressions match the golden model", False, (p, q))
            slots += 1
            waste += (a or b) != sum(x)
            idle += x[0] > a or x[1] > b
            if (p, q) == (8, 5) and a and b:
                both.append(x[0])
    ck("A3 the .sv assign expressions, at declared widths, match the golden model (grants and credit)", True, f"{slots} random-request slots, {len(ratios) + 4} parameter pairs")
    ck("A4 no slot wasted, no idle client granted, never two grants", waste == idle == 0)
    a, both = CreditArbiter(8, 5), []
    for _ in range(20000):
        x, y = g(10) < 7, g(10) < 7
        z = a.step(x, y)
        if x and y:
            both.append(z[0])
    ck("A5 with random requests, contended slots keep the 12/13 bound", service_error(both, 8, 13) == Fr(12, 13), f"{len(both)} contended of 20000 slots")
    broken = text.replace("sum >= W'(M)", "sum > W'(M)")
    b, c = RtlExpressions(broken, 8, 5), CreditArbiter(8, 5)
    ck("A6 the comparison has teeth: changing >= to > in the .sv text is detected", broken != text and any(b.step(1, 1) != c.step(1, 1) for _ in range(13)))
    ck("A7 guards", refuses(CreditArbiter, 0, 1) and refuses(RtlExpressions, "module x; endmodule", 8, 5))
    return ck.done()


if __name__ == "__main__":
    sys.exit(selftest())
