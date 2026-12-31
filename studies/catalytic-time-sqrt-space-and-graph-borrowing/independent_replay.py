"""Independent field and tree oracle, bounded regression edition.

Uses a multiplicative orbit and Boolean polynomial coefficients. The separate
external audit checks the packed implementation and movement histories.
"""
from __future__ import annotations

import hashlib
import os
import sys
from fractions import Fraction

# ---------------------------------------------------------------------------
# Check framework (no bare asserts anywhere in this file)
# ---------------------------------------------------------------------------


class Oracle:
    def __init__(self) -> None:
        self.checks = 0
        self.failures: list[str] = []
        self.notes: list[str] = []
        self.section = "init"

    def set_section(self, name: str) -> None:
        self.section = name
        self.notes.append("== " + name)

    def check(self, cond: bool, msg) -> bool:
        self.checks += 1
        if not cond:
            text = msg() if callable(msg) else msg
            if len(self.failures) < 64:
                self.failures.append(self.section + ": " + str(text))
        return bool(cond)

    def note(self, msg: str) -> None:
        self.notes.append(msg)


def log2_ceil(n: int) -> int:
    if n <= 1:
        return 0
    return (n - 1).bit_length()


def ceil_div(a: int, b: int) -> int:
    return -(-a // b)


class Lcg:
    """Deterministic LCG (no library PRNG, no version dependence)."""

    def __init__(self, seed: int) -> None:
        self.state = seed & 0x7FFFFFFF

    def next(self) -> int:
        self.state = (self.state * 1103515245 + 12345) & 0x7FFFFFFF
        return self.state

    def below(self, n: int) -> int:
        return self.next() % n


def factor_distinct(n: int) -> list[int]:
    out: list[int] = []
    d = 2
    m = n
    while d * d <= m:
        if m % d == 0:
            out.append(d)
            while m % d == 0:
                m //= d
        d += 1
    if m > 1:
        out.append(m)
    return out


# ---------------------------------------------------------------------------
# Section A: exact GF(2^q) arithmetic from scratch (polynomial basis)
# ---------------------------------------------------------------------------


def poly_deg(p: int) -> int:
    return p.bit_length() - 1


def poly_mod(a: int, m: int) -> int:
    dm = poly_deg(m)
    while a and poly_deg(a) >= dm:
        a ^= m << (poly_deg(a) - dm)
    return a


def poly_mulmod(a: int, b: int, m: int) -> int:
    r = 0
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
    return poly_mod(r, m)


def poly_gcd(a: int, b: int) -> int:
    while b:
        a, b = b, poly_mod(a, b)
    return a


def poly_powmod(base: int, e: int, m: int) -> int:
    r = 1
    b = poly_mod(base, m)
    while e:
        if e & 1:
            r = poly_mulmod(r, b, m)
        b = poly_mulmod(b, b, m)
        e >>= 1
    return r


def is_irreducible(p: int, q: int) -> bool:
    """Rabin irreducibility test over GF(2) for degree-q polynomial p."""
    x = 2
    if poly_powmod(x, 1 << q, p) != x:
        return False
    for r in factor_distinct(q):
        if poly_gcd(poly_powmod(x, 1 << (q // r), p) ^ x, p) != 1:
            return False
    return True


def find_irreducible(q: int) -> int:
    low = 1
    while low < (1 << q):
        p = (1 << q) | low
        if is_irreducible(p, q):
            return p
        low += 2
    return 0


class GF2q:
    """GF(2^q) with log/exp tables built from a primitive element."""

    def __init__(self, q: int) -> None:
        self.q = q
        self.size = 1 << q
        self.mod = find_irreducible(q)
        self.order = self.size - 1  # m = |F| - 1
        self.m = self.order
        self.gen = self._find_generator()
        self.exp = [0] * self.order
        self.log = [0] * self.size
        e = 1
        for i in range(self.order):
            self.exp[i] = e
            self.log[e] = i
            e = self._mul_slow(e, self.gen)
        self.opow = [self.exp[i % self.order] for i in range(self.order + 1)]
        self.oinv = [self.exp[(-i) % self.order] for i in range(self.order + 1)]

    def _mul_slow(self, a: int, b: int) -> int:
        r = 0
        aa = a
        bb = b
        while bb:
            if bb & 1:
                r ^= aa
            bb >>= 1
            aa <<= 1
            if aa & self.size:
                aa ^= self.mod
        return r

    def _find_generator(self) -> int:
        primes = factor_distinct(self.order)
        for g in range(2, self.size):
            ok = True
            for r in primes:
                if self._pow_slow(g, self.order // r) == 1:
                    ok = False
                    break
            if ok:
                return g
        return 0

    def _pow_slow(self, a: int, e: int) -> int:
        r = 1
        b = a
        while e:
            if e & 1:
                r = self._mul_slow(r, b)
            b = self._mul_slow(b, b)
            e >>= 1
        return r

    # ring interface used by the catalytic engine
    def add(self, a: int, b: int) -> int:
        return a ^ b

    def mul(self, a: int, b: int) -> int:
        if a == 0 or b == 0:
            return 0
        return self.exp[(self.log[a] + self.log[b]) % self.order]

    def div(self, a: int, b: int) -> int:
        if a == 0:
            return 0
        return self.exp[(self.log[a] - self.log[b]) % self.order]

    def from_bit(self, bit: int) -> int:
        return bit & 1

    def inv(self, a: int) -> int:
        return self.exp[(self.order - self.log[a]) % self.order]


class PrimeRing:
    """Z/pZ for odd prime p (matched null: catalytic cancellation must FAIL)."""

    def __init__(self, p: int) -> None:
        self.p = p
        self.order = p - 1
        self.m = self.order
        self.gen = self._primitive_root()
        self.opow = [pow(self.gen, i, p) for i in range(self.order + 1)]

    def _primitive_root(self) -> int:
        primes = factor_distinct(self.p - 1)
        for g in range(2, self.p):
            ok = True
            for r in primes:
                if pow(g, (self.p - 1) // r, self.p) == 1:
                    ok = False
                    break
            if ok:
                return g
        return 0

    def add(self, a: int, b: int) -> int:
        return (a + b) % self.p

    def mul(self, a: int, b: int) -> int:
        return (a * b) % self.p

    def div(self, a: int, b: int) -> int:
        return (a * pow(b, self.p - 2, self.p)) % self.p

    def from_bit(self, bit: int) -> int:
        return bit % self.p


def horner(ring, coeffs: list[int], x: int) -> int:
    acc = 0
    for c in reversed(coeffs):
        acc = ring.add(ring.mul(acc, x), c)
    return acc


def eval_bivar(ring, c2d: list[list[int]], z1: int, z2: int) -> int:
    acc = 0
    for j, row in enumerate(c2d):
        p1 = 1
        for _ in range(j):
            p1 = ring.mul(p1, z1)
        acc_row = 0
        for k, c in enumerate(row):
            if c:
                p2 = 1
                for _ in range(k):
                    p2 = ring.mul(p2, z2)
                acc_row = ring.add(acc_row, ring.mul(c, p2))
        acc = ring.add(acc, ring.mul(p1, acc_row))
    return acc


_FIELD_CACHE: dict[int, GF2q] = {}


def get_field(q: int) -> GF2q:
    if q not in _FIELD_CACHE:
        _FIELD_CACHE[q] = GF2q(q)
    return _FIELD_CACHE[q]


def section_field_identity(oracle: Oracle) -> None:
    oracle.set_section("A: GF(2^q) construction + Eq.5 interpolation identity")
    for q in (2, 3, 4, 8, 16):
        F = get_field(q)
        oracle.check(F.mod != 0 and is_irreducible(F.mod, q), f"q={q}: irreducible modulus found")
        oracle.check(F.gen != 0, f"q={q}: primitive element found")
        oracle.check(F._pow_slow(F.gen, F.order) == 1, f"q={q}: gen^order == 1")
        ok = True
        for r in factor_distinct(F.order):
            if F._pow_slow(F.gen, F.order // r) == 1:
                ok = False
        oracle.check(ok, f"q={q}: gen has full order {F.order}")
        ok = all(F.exp[F.log[a]] == a for a in range(1, F.size))
        oracle.check(ok, f"q={q}: exp/log tables consistent")
        rng = Lcg(1000 + q)
        ok = True
        for _ in range(200):
            a = rng.below(F.size)
            b = rng.below(F.size)
            c = rng.below(F.size)
            if F.mul(a, F.add(b, c)) != F.add(F.mul(a, b), F.mul(a, c)):
                ok = False
            if a != 0 and F.mul(a, F.inv(a)) != 1:
                ok = False
        oracle.check(ok, f"q={q}: distributivity + inverse spot checks (200 random triples)")

    # Eq. 5: sum_{i=1}^{m} P(w^i * x + v) == P(v) for deg P < m, char 2.
    for q in (2, 3, 4, 8, 16):
        F = get_field(q)
        m = F.order
        maxdeg = min(m - 1, 10)
        cases = 0
        bad = 0
        for seed in range(1 if q == 16 else 4):
            rng = Lcg(seed * 7919 + 17 + q)
            deg = 1 + rng.below(maxdeg)
            coeffs = [rng.below(F.size) for _ in range(deg + 1)]
            alt = 0
            for k in range(0, q, 2):
                alt |= 1 << k
            xs = [0, F.size - 1, alt, alt ^ (F.size - 1), rng.below(F.size), F.opow[rng.below(m)]]
            vs = [0, F.size - 1, alt, rng.below(F.size), F.opow[rng.below(m)]]
            for x in (xs[-2:] if q == 16 else xs):
                for v in (vs[-2:] if q == 16 else vs):
                    s = 0
                    for i in range(1, m + 1):
                        arg = F.add(F.mul(F.opow[i], x), v)
                        s = F.add(s, horner(F, coeffs, arg))
                    expect = horner(F, coeffs, v)
                    cases += 1
                    if s != expect:
                        bad += 1
        oracle.check(bad == 0, lambda: f"q={q}: Eq.5 univariate identity {cases} cases, {bad} failures")
        oracle.note(f"q={q}: Eq.5 univariate cases={cases} failures={bad}")


    # Total degree, not separate degree, controls line interpolation.
    for q in (2, 3, 4):
        F = get_field(q)
        m = F.order
        rng = Lcg(91 + q)
        for _ in range(12):
            d = min(3, m - 1)
            coeff = [[rng.below(F.size) if i+j <= d else 0 for j in range(d+1)]
                     for i in range(d+1)]
            a, b, x, y = [rng.below(F.size) for _ in range(4)]
            total = 0
            for z in range(1, F.size):
                total ^= eval_bivar(F, coeff, a ^ F.mul(x,z), b ^ F.mul(y,z))
            oracle.check(total == eval_bivar(F,coeff,a,b), "total degree")
        oracle.check(all(F._pow_slow(z, m) == 1 for z in range(1, F.size)),
                     "degree boundary witness")
    # Unweighted sums have an extra factor of p-1 in odd characteristic.
    for p in (7, 13, 101, 65521):
        for v in (1, 2, 3):
            expected = (v*v+1) % p
            total = sum(((v+3*z)**2+1) % p for z in range(1,p)) % p
            oracle.check(total == (-expected) % p and total != expected, "unweighted odd field")
            oracle.check(total * pow(p-1,-1,p) % p == expected, "normalized odd field")


# ---------------------------------------------------------------------------
# Section B: independent catalytic tree evaluator (Add procedure) + attacks
# ---------------------------------------------------------------------------


def make_fn(kind: str, d: int, b: int):
    mask = (1 << b) - 1
    if kind == "xor":
        def fn(xs):
            r = 0
            for x in xs:
                r ^= x
            return r & mask
        return fn
    if kind == "and":
        def fn(xs):
            r = mask
            for x in xs:
                r &= x
            return r & mask
        return fn
    if kind == "or":
        def fn(xs):
            r = 0
            for x in xs:
                r |= x
            return r & mask
        return fn
    if kind == "addmod":
        def fn(xs):
            return sum(xs) & mask
        return fn
    if kind == "nand":
        def fn(xs):
            r = mask
            for x in xs:
                r &= x
            return (~r) & mask
        return fn
    raise ValueError(kind)


FN_KINDS = ("xor", "and", "or", "addmod", "nand")


class CatConfig:
    """A concrete tree-evaluation instance + precomputed multilinear extensions."""

    def __init__(self, oracle: Oracle, d: int, b: int, h: int, seed: int, ring) -> None:
        self.d = d
        self.b = b
        self.h = h
        self.ring = ring
        self.n = d * b
        self.m = ring.m
        oracle.check(self.m > self.n, f"cfg d={d} b={b} h={h}: need m={self.m} > d*b={self.n} (deg f~ < m)")
        rng = Lcg(seed)
        # full d-ary tree of height h, BFS ids; children have larger ids
        total = 1
        level = [0]
        children: list[tuple[int, ...]] = [()]
        kinds: list[str] = [""]
        leaf_val = [0]
        frontier = [0]
        for lev in range(h):
            nxt: list[int] = []
            for u in frontier:
                ch = []
                for _ in range(d):
                    children.append(())
                    kinds.append("")
                    leaf_val.append(0)
                    level.append(lev + 1)
                    ch.append(len(children) - 1)
                    nxt.append(len(children) - 1)
                children[u] = tuple(ch)
                kinds[u] = FN_KINDS[rng.below(len(FN_KINDS))]
            frontier = nxt
            total += len(nxt)
        for u in frontier:
            leaf_val[u] = rng.below(1 << b)
        self.N = len(children)
        self.children = children
        self.level = level
        self.leaf_val = leaf_val
        self.kinds = kinds
        # direct evaluation (ground truth, independent of catalytic machinery)
        direct = [0] * self.N
        for u in range(self.N - 1, -1, -1):
            if not children[u]:
                direct[u] = leaf_val[u]
            else:
                fn = make_fn(kinds[u], d, b)
                direct[u] = fn(tuple(direct[c] for c in children[u]))
        self.direct = direct
        # multilinear extension coefficients per node per output bit (SOS Mobius)
        self.fpolys: dict[int, list[list[int]]] = {}
        mask_b = (1 << b) - 1
        for u in range(self.N):
            if not children[u]:
                continue
            fn = make_fn(kinds[u], d, b)
            n = self.n
            size = 1 << n
            monos_per_bit: list[list[int]] = []
            for j in range(b):
                tab = [0] * size
                for a in range(size):
                    xs = tuple((a >> (r * b)) & mask_b for r in range(d))
                    tab[a] = (fn(xs) >> j) & 1
                c = tab[:]
                for k in range(n):
                    bit = 1 << k
                    for s in range(size):
                        if s & bit:
                            c[s] ^= c[s ^ bit]
                monos_per_bit.append([s for s in range(size) if c[s]])
            self.fpolys[u] = monos_per_bit
        # expected number of Add calls (audit events) for a full run
        v = 1
        for _ in range(h):
            v = 1 + 2 * d * self.m * v
        self.expected_visits = v


def snapshot(regs) -> tuple[int, ...]:
    return tuple(x for reg in regs for x in reg)


def eval_fpoly(ring, monos: list[int], z: list[int]) -> int:
    acc = ring.from_bit(0)
    one = ring.from_bit(1)
    for s in monos:
        prod = one
        mm = s
        while mm:
            low = mm & (-mm)
            k = low.bit_length() - 1
            prod = ring.mul(prod, z[k])
            mm &= mm - 1
        acc = ring.add(acc, prod)
    return acc


class DepthExceeded(Exception):
    pass


def cat_add(cfg: CatConfig, ring, u: int, regs: list[list[int]], depth: int,
            audit, max_depth: int) -> None:
    """Independent implementation of the catalytic Add procedure.

    Contract: on return, regs[0..d-1] are bit-for-bit identical to entry and
    regs[d] (the output block) has v_u added into it (ring addition).
    """
    if depth > max_depth:
        raise DepthExceeded("depth limit")
    d = cfg.d
    b = cfg.b
    before = snapshot(regs)
    children = cfg.children[u]
    if not children:
        v = cfg.leaf_val[u]
        reg = regs[d]
        for j in range(b):
            reg[j] = ring.add(reg[j], ring.from_bit((v >> j) & 1))
        audit(u, depth, before, snapshot(regs), v)
        return
    m = ring.m
    opow = ring.opow
    for i in range(1, m + 1):
        w = opow[i]
        # phase 1: load children values into registers, scaled by w^i
        for r in range(d):
            regs.append(regs.pop(0))
            last = regs[d]
            for j in range(b):
                last[j] = ring.mul(last[j], w)
            cat_add(cfg, ring, children[r], regs, depth + 1, audit, max_depth)
        # phase 2: accumulate f~_u(w^i x + v) into the output register
        z: list[int] = []
        for r in range(1, d + 1):
            z.extend(regs[r])
        yreg = regs[0]
        monos = cfg.fpolys[u]
        for j in range(b):
            yreg[j] = ring.add(yreg[j], eval_fpoly(ring, monos[j], z))
        # phase 3: restore registers (char-2 cancellation of the second +v)
        for r in range(d - 1, -1, -1):
            cat_add(cfg, ring, children[r], regs, depth + 1, audit, max_depth)
            last = regs[d]
            for j in range(b):
                last[j] = ring.div(last[j], w)
            regs.insert(0, regs.pop())
    audit(u, depth, before, snapshot(regs), cfg.direct[u])


def make_pattern(cfg: CatConfig, ring, pat: str) -> list[list[int]]:
    d = cfg.d
    b = cfg.b
    size = getattr(ring, "size", 1 << cfg.n)
    m = ring.m
    regs: list[list[int]] = []
    flat = (d + 1) * b
    if pat == "zeros":
        vals = [ring.from_bit(0)] * flat
    elif pat == "ones":
        vals = [size - 1] * flat
    elif pat == "alt":
        q = max(1, (size - 1).bit_length())
        a = 0
        for k in range(0, q, 2):
            a |= 1 << k
        a &= size - 1
        bb = a ^ (size - 1)
        vals = [(a if p % 2 == 0 else bb) for p in range(flat)]
    elif pat == "omega":
        vals = [ring.opow[p % m] for p in range(flat)]
    elif pat == "nearmax":
        vals = [size - 1 - (p % 4) for p in range(flat)]
    elif pat == "xeqv":
        v = cfg.direct[0]
        vals = [ring.from_bit((v >> (p % b)) & 1) for p in range(flat)]
    elif pat == "walk0":
        vals = [ring.from_bit(1) if p == 0 else ring.from_bit(0) for p in range(flat)]
    elif pat == "walkN":
        vals = [ring.from_bit(1) if p == flat - 1 else ring.from_bit(0) for p in range(flat)]
    elif pat.startswith("prng"):
        rng = Lcg(int(pat[4:]))
        vals = [rng.below(size) for _ in range(flat)]
    else:
        raise ValueError(pat)
    it = iter(vals)
    for _ in range(d + 1):
        regs.append([next(it) for _ in range(b)])
    return regs


def run_catalytic_attack(oracle: Oracle, cfg: CatConfig, ring, pat: str,
                         label: str, double: bool) -> None:
    d = cfg.d
    b = cfg.b
    flat = (d + 1) * b
    regs = make_pattern(cfg, ring, pat)
    initial = snapshot(regs)
    events: list[tuple] = []

    def audit(u, depth, before, after, v):
        events.append((u, depth, before, after, v))

    cat_add(cfg, ring, 0, regs, 0, audit, 1000)
    # 1) every return event: non-output blocks bit-identical, output block += v_u
    bad = 0
    first = ""
    for (u, depth, before, after, v) in events:
        if len(before) != flat or len(after) != flat:
            bad += 1
            continue
        for p in range(flat):
            if p >= d * b:
                exp = ring.add(before[p], ring.from_bit((v >> (p - d * b)) & 1))
            else:
                exp = before[p]
            if after[p] != exp:
                bad += 1
                if not first:
                    first = f"node={u} depth={depth} pos={p} before={before[p]} after={after[p]} exp={exp}"
                break
    oracle.check(bad == 0, lambda: f"{label}/{pat}: {bad} audit violations; first {first}")
    # 2) final tape: identical to initial except output block += v_root
    final = snapshot(regs)
    v_root = cfg.direct[0]
    ok = True
    for p in range(flat):
        if p >= d * b:
            exp = ring.add(initial[p], ring.from_bit((v_root >> (p - d * b)) & 1))
        else:
            exp = initial[p]
        if final[p] != exp:
            ok = False
    oracle.check(ok, f"{label}/{pat}: final tape != initial(+v_root in output block)")
    # 3) coverage: every node visited, at depth == its tree level, exact count
    visited = set(u for (u, _, _, _, _) in events)
    oracle.check(visited == set(range(cfg.N)), f"{label}/{pat}: node coverage {len(visited)}/{cfg.N}")
    depthok = all(depth == cfg.level[u] for (u, depth, _, _, _) in events)
    oracle.check(depthok, f"{label}/{pat}: depth==level for all {len(events)} events")
    oracle.check(len(events) == cfg.expected_visits,
                 f"{label}/{pat}: event count {len(events)} != expected {cfg.expected_visits}")
    # 4) double call: char-2 cancellation must restore the ENTIRE tape bit-for-bit
    if double:
        events2: list[tuple] = []

        def audit2(u, depth, before, after, v):
            events2.append((u, depth, before, after, v))

        cat_add(cfg, ring, 0, regs, 0, audit2, 1000)
        oracle.check(snapshot(regs) == initial,
                     f"{label}/{pat}: double-call full-tape restoration FAILED")
        oracle.check(len(events2) == cfg.expected_visits,
                     f"{label}/{pat}: double-call event count mismatch")


def section_catalytic(oracle: Oracle) -> None:
    oracle.set_section("B: adversarial catalytic tape-restoration attack (independent Add)")
    configs = [
        # (d, b, q, h, seed, patterns, double)
        (2, 1, 2, 3, 11, ["zeros", "ones", "alt", "omega", "nearmax", "xeqv", "prng0", "prng1", "prng2"], True),
        (2, 2, 3, 2, 22, ["ones", "alt", "prng0", "prng1"], True),
        (2, 2, 3, 2, 23, ["zeros", "ones", "alt", "omega", "nearmax", "xeqv", "walk0", "walkN", "prng0", "prng1", "prng2", "prng3"], False),
        (3, 1, 3, 2, 33, ["ones", "prng0"], True),
        (3, 1, 3, 2, 34, ["zeros", "ones", "alt", "omega", "xeqv", "prng0", "prng1"], False),
        (2, 2, 4, 2, 44, ["ones", "alt", "prng0", "prng1"], True),
        (2, 1, 8, 1, 55, ["ones", "omega", "prng0"], False),
    ]
    for (d, b, q, h, seed, pats, double) in configs:
        F = get_field(q)
        cfg = CatConfig(oracle, d, b, h, seed, F)
        label = f"d={d},b={b},GF(2^{q}),h={h}"
        oracle.note(f"config {label}: nodes={cfg.N} m={cfg.m} expected_events={cfg.expected_visits}")
        for pat in pats:
            run_catalytic_attack(oracle, cfg, F, pat, label, double and pat == pats[0])


# ---------------------------------------------------------------------------
def external(oracle):
    from pathlib import Path
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    import catalytic_sqrt_space as measured
    import catalytic_graph_inference as inference
    import williams_blocks as machine
    oracle.set_section("Independent oracle against executable interfaces")
    for q in (2, 3):
        d, b, h = 2, q - 1, 2
        for seed in (1, 39, 71):
            cfg = CatConfig(oracle, d, b, h, seed, get_field(q))
            nodes = {}
            for u in range(cfg.N):
                if cfg.children[u]:
                    gate = make_fn(cfg.kinds[u], d, b)
                else:
                    gate = lambda xs, x=cfg.leaf_val[u]: x
                nodes[u] = tuple(cfg.children[u]), gate
            for base in (2, 17, 4):
                plan = measured.Plan(b, d, base=base)
                tape = [plan.size - 1 if i % 2 else (seed % plan.size) for i in range(d*b)]
                saved = tape.copy()
                depth_counts = [0] * (h+1)
                def observe(node, depth, target, before, after):
                    depth_counts[depth] += 1
                    lo, hi = target * b, target * b + b
                    oracle.check(before[:lo]+before[hi:] == after[:lo]+after[hi:], "borrow")
                value = measured.evaluate(nodes, 0, plan, tape, observe)
                oracle.check(value == cfg.direct[0] and tape == saved, "root")
                oracle.check(depth_counts == [(2*d*(d*b+1))**i for i in range(h+1)], "calls")
    args = (2, 1, (("put", 0, 0, 1), ("put", 1, 0, 0)), 0, (0, 0))
    nodes, root, b, d, _ = inference.compile_graph(*args)
    tape = [7] * (b*d)
    plan = measured.Plan(b, d)
    value = measured.evaluate(nodes, root, plan, tape)
    (x, left, right), fn = nodes[root]
    nodes[root] = ((x, right, left), fn)
    wrong = measured.evaluate(nodes, root, plan, tape)
    oracle.check((value, wrong) == (0, 1) and tape == [7]*(b*d), "scrambled null")
    # Exhaustive breadth-first placement with arbitrary free deletion.
    deps = (0, 0, 0, 5, 10, 17)
    dag = {i: (tuple(j for j in range(i) if dep >> j & 1), None)
           for i, dep in enumerate(deps)}
    points = []
    for cap in range(1, 7):
        seen = {0}
        for steps in range(1, 10):
            more = set()
            for state in seen:
                for i, dep in enumerate(deps):
                    if dep & state != dep or (state >> i) & 1 or state.bit_count() >= cap:
                        continue
                    z = state | (1 << i)
                    more.update(u for u in range(64) if (u & z) == u)
            if any(u & 32 for u in more):
                if not points or steps < points[-1][1]:
                    points.append((cap, steps))
                break
            seen.update(more)
    oracle.check(tuple(points) == inference.pebble(dag, 5) == ((3, 7), (4, 6)), "pebbles")
    clean, failed = inference.cliff(6, 8)
    oracle.check(clean == (0,0,0,0,0,0,1) and failed == (192,32,240,8,252,2,0), "lossy null")
    oracle.check(machine.solve(0, 1, 4, measured, [7,5,3,1,4,6]) == (2,1), "two-tape solve")
    oracle.check(measured.crossover() == 793, "threshold")


if __name__ == "__main__":
    oracle = Oracle()
    section_field_identity(oracle)
    section_catalytic(oracle)
    external(oracle)
    if oracle.failures:
        raise RuntimeError(oracle.failures[:8])
    print("Independent field, tree, external translations, nulls and pebbling checks", oracle.checks)
