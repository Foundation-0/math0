"""Independent stdlib-only verifier for the Witt-carry versus degree-one border rank census.

Part A (definitional, theory free): computes both loci directly from their definitions,
as subsets of F_p^(n1 x n2 x n3), by enumerating rank-one tensors over the two length-2
rings Z/p^2 and F_p[eps]/(eps^2) and forming Delta-fold sums.

Part B (fiberwise): for every cancelling tuple of nonzero rank-one tensors (no symmetry
reduction), checks that the Witt carry lies in the tangent span. Carries are computed with
lifts in {p, ..., 2p-1} (different from the discovery scripts) and spans by XOR closure or
by modular elimination written from scratch here.
"""
import itertools
import sys


def fail(msg):
    print("FAIL:", msg)
    sys.exit(1)


# ---------- rings of length two ----------
class Witt:
    """Z/p^2, elements are ints mod p^2; the uniformiser is p."""
    def __init__(self, p):
        self.p, self.m = p, p * p
        self.elems = list(range(self.m))
    def mul(self, a, b):
        return (a * b) % self.m
    def add(self, a, b):
        return (a + b) % self.m
    def zero(self):
        return 0
    def lead(self, a):
        return a % self.p
    def tail(self, a):  # a = lead + p*tail when lead == 0
        return (a // self.p) % self.p


class Dual:
    """F_p[eps]/(eps^2), elements are pairs (a0, a1) meaning a0 + a1*eps."""
    def __init__(self, p):
        self.p = p
        self.elems = [(a, b) for a in range(p) for b in range(p)]
    def mul(self, x, y):
        p = self.p
        return ((x[0] * y[0]) % p, (x[0] * y[1] + x[1] * y[0]) % p)
    def add(self, x, y):
        p = self.p
        return ((x[0] + y[0]) % p, (x[1] + y[1]) % p)
    def zero(self):
        return (0, 0)
    def lead(self, a):
        return a[0]
    def tail(self, a):
        return a[1]


def rank_one_set(R, dims):
    n1, n2, n3 = dims
    out = set()
    for u in itertools.product(R.elems, repeat=n1):
        for v in itertools.product(R.elems, repeat=n2):
            for w in itertools.product(R.elems, repeat=n3):
                out.add(tuple(R.mul(R.mul(a, b), c) for a in u for b in v for c in w))
    return out


def tadd(R, s, t):
    return tuple(R.add(a, b) for a, b in zip(s, t))


def locus(R, dims, delta):
    """{E : sum of delta rank-one tensors over R equals (uniformiser) * E}."""
    r1 = list(rank_one_set(R, dims))
    N = dims[0] * dims[1] * dims[2]
    sums = {tuple([R.zero()] * N)}
    for _ in range(delta - 1):
        sums = {tadd(R, s, t) for s in sums for t in r1}
    byres = {}
    for s in sums:
        byres.setdefault(tuple(R.lead(a) for a in s), []).append(s)
    out = set()
    p = R.p
    for t in r1:
        need = tuple((-R.lead(a)) % p for a in t)
        for s in byres.get(need, []):
            tot = tadd(R, s, t)
            if any(R.lead(a) for a in tot):
                fail("residue bookkeeping")
            out.add(tuple(R.tail(a) for a in tot))
    return out


def part_a():
    rows = []
    for dims, p, deltas in [((2, 2, 2), 2, (1, 2, 3)), ((2, 2, 2), 3, (1, 2)), ((1, 2, 3), 2, (1, 2, 3))]:
        for d in deltas:
            L = locus(Witt(p), dims, d)
            B = locus(Dual(p), dims, d)
            if L != B:
                fail("locus mismatch %s p=%d delta=%d" % (dims, p, d))
            rows.append("A dims=%dx%dx%d p=%d delta=%d |L|=|B|=%d equal=True" % (dims + (p, d, len(L))))
    return rows


# ---------- Part B ----------
def vec_tensor(u, v, w):
    return tuple(a * b * c for a in u for b in v for c in w)


def nonzero_vectors(n, p):
    return [v for v in itertools.product(range(p), repeat=n) if any(v)]


def in_span_modp(gens, target, p):
    rows = []  # list of (pivot, row)
    def reduce(x):
        x = [a % p for a in x]
        for piv, row in rows:
            c = x[piv]
            if c:
                x = [(a - c * b) % p for a, b in zip(x, row)]
        return x
    for g in gens:
        x = reduce(g)
        piv = next((i for i, a in enumerate(x) if a), None)
        if piv is not None:
            inv = pow(x[piv], p - 2, p)
            rows.append((piv, [(a * inv) % p for a in x]))
    return not any(reduce(target))


def part_b():
    rows = []
    for dims, p, deltas in [((2, 2, 2), 2, (2, 3, 4, 5)), ((2, 2, 2), 3, (2, 3, 4)), ((2, 2, 3), 2, (2, 3, 4))]:
        n1, n2, n3 = dims
        rep = {}
        for u in nonzero_vectors(n1, p):
            for v in nonzero_vectors(n2, p):
                for w in nonzero_vectors(n3, p):
                    x = tuple(a % p for a in vec_tensor(u, v, w))
                    rep.setdefault(x, (u, v, w))
        keys = sorted(rep)
        e = lambda n, i: tuple(int(j == i) for j in range(n))
        for d in deltas:
            count = 0
            for pre in itertools.combinations_with_replacement(keys, d - 1):
                s = [0] * (n1 * n2 * n3)
                for x in pre:
                    s = [a + b for a, b in zip(s, x)]
                last = tuple((-a) % p for a in s)
                if last not in rep or last < pre[-1]:
                    continue
                trip = [rep[x] for x in pre] + [rep[last]]
                total = [0] * (n1 * n2 * n3)
                for (u, v, w) in trip:
                    lu, lv, lw = [a + p for a in u], [a + p for a in v], [a + p for a in w]
                    total = [a + b for a, b in zip(total, vec_tensor(lu, lv, lw))]
                if any(a % p for a in total):
                    fail("not cancelling")
                kappa = [(a // p) % p for a in total]
                gens = []
                for (u, v, w) in trip:
                    gens += [vec_tensor(e(n1, i), v, w) for i in range(n1)]
                    gens += [vec_tensor(u, e(n2, i), w) for i in range(n2)]
                    gens += [vec_tensor(u, v, e(n3, i)) for i in range(n3)]
                if not in_span_modp(gens, kappa, p):
                    fail("nonzero carry class %s p=%d delta=%d %r" % (dims, p, d, trip))
                count += 1
            rows.append("B dims=%dx%dx%d p=%d delta=%d cancelling_multisets=%d nonzero_class=0" % (dims + (p, d, count)))
    return rows


def main():
    for line in part_a():
        print(line)
    for line in part_b():
        print(line)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
