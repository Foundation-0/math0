"""Packed catalytic tree execution and exact block budgeting.

Host objects emulating combinational logic, audits and plan constants
are separate from the registered machine described in the report.
"""
import json
import sys
from pathlib import Path

if str(Path(__file__).resolve().parent) not in sys.path:
    sys.path.insert(0, str(Path(__file__).resolve().parent))
from catalytic_ring import Ring
import williams_blocks


def require(condition, why):
    if not condition:
        raise ValueError(why)


def L(states):
    return (states - 1).bit_length()


def _geometry(b, d, chunk):
    require(all(type(x) is int and x >= 1 for x in (b, d, chunk)) and chunk <= b,
            "need positive widths, chunk <= b and positive fan-in")
    m = (b + chunk - 1) // chunk
    tail = b - (m - 1) * chunk
    degree = d * ((m - 1) * ((1 << chunk) - 1) + (1 << tail) - 1)
    return m, tail, degree + 1


def _basis(r, x, points, i):
    num = den = 1
    for j, z in enumerate(points):
        if i != j:
            num = r.mul(num, r.sub(x, z))
            den = r.mul(den, r.sub(points[i], z))
    return r.mul(num, r.inv(den))


class Plan:
    """Parameters and data-independent interpolation constants."""

    def __init__(self, b, d, chunk=1, base=2, *, limbs=None):
        m, tail, n = _geometry(b, d, chunk)
        require(type(base) is int and base >= 2, "invalid base")
        self.b, self.d, self.chunk, self.words = b, d, chunk, m
        self.widths = (chunk,) * (m - 1) + (tail,)
        if limbs is not None:
            require(type(limbs) is int and 1 <= limbs <= b, "bad limb count")
            width, longer = divmod(b, limbs)
            self.widths = (width + 1,) * longer + (width,) * (limbs - longer)
            self.chunk, self.words = max(self.widths), limbs
            n = 1 + d * sum((1 << x) - 1 for x in self.widths)
        self.offsets = tuple(sum(self.widths[:i]) for i in range(self.words))
        self.N = n
        self.ring = r = Ring(base, L(n + 1) if base & (base - 1) == 0 else 1)
        self.size = r.size
        require(r.residue_size > n, "need D+1 distinct nonzero residues")
        self.points = tuple(r.point(i) for i in range(1, n + 1))
        self.inverse = tuple(r.inv(x) for x in self.points)
        self.weight = tuple(_basis(r, 0, self.points, i) for i in range(n))
        self.grid = {u: tuple(r.point(i) for i in range(1 << u)) for u in self.widths}

    def encode(self, x):
        require(type(x) is int and 0 <= x < (1 << self.b), "gate outside alphabet")
        return tuple(self.ring.point((x >> self.offsets[i]) & ((1 << width) - 1))
                     for i, width in enumerate(self.widths))

    def decode(self, symbols):
        x = 0
        for i, width in enumerate(self.widths):
            j = self.ring.unpack(symbols[i])
            require(j < 1 << width, "noncanonical output")
            x |= j << self.offsets[i]
        return x


def _child(tgt, j, d):
    return (tgt + 1 + j) % (d + 1)


def _resolve(nodes, root, plan, stack):
    """Path, sign and physical register name are functions of return codes."""
    d = plan.d
    node, tgt, negative = root, d, False
    for frame in stack:
        negative, j = divmod(frame % (2 * d), d)
        node = nodes[node][0][j]
        tgt = _child(tgt, j, d)
    return node, tgt, negative


def _scale(tape, tgt, factor, p):
    for i in range(tgt * p.words, (tgt + 1) * p.words):
        tape[i] = p.ring.mul(tape[i], factor)


def _accumulate(tape, tgt, negative, p, output, weight):
    r = p.ring
    op = r.sub if negative else r.add
    for i, value in enumerate(p.encode(output), tgt * p.words):
        tape[i] = op(tape[i], r.mul(weight, value))


def _grid(tape, tgt, negative, p, arity, gate, sample):
    """Stream the Boolean grid. Each step modifies just the target."""
    r = p.ring
    # The basis values are pure wires from the unchanged child registers.
    basis = []
    for j in range(arity):
        start = _child(tgt, j, p.d) * p.words
        for i, width in enumerate(p.widths):
            pts = p.grid[width]
            basis.append(tuple(_basis(r, tape[start + i], pts, u) for u in range(len(pts))))
    mask = (1 << p.b) - 1
    for counter in range(1 << (arity * p.b)):
        inputs = tuple((counter >> (j * p.b)) & mask for j in range(arity))
        weight = p.weight[sample]
        bits = counter
        for i, row in enumerate(basis):
            weight = r.mul(weight, row[bits & (len(row) - 1)])
            bits >>= p.widths[i % p.words]
        _accumulate(tape, tgt, negative, p, gate(inputs), weight)


def evaluate(nodes, root, plan, tape, audit=None, *, truncate_once=False):
    """Run a finite acyclic gate oracle. Only audit mode takes snapshots."""
    p = plan
    d, m, stride = p.d, p.words, 2 * p.d + 1
    require(type(tape) is list and len(tape) == d * m and
            all(type(x) is int and 0 <= x < p.size for x in tape), "invalid tape")
    end = stride * p.N
    pc = 0
    stack = []
    tape.extend([0] * m)
    if audit is not None:
        snapshots = [tuple(tape)]
    while pc != end + 1:
        node, tgt, neg = _resolve(nodes, root, p, stack)
        children, gate = nodes[node]
        arity = len(children)
        require(arity <= d, "fan-in exceeds plan")
        if not arity and pc == 0:
            _accumulate(tape, tgt, neg, p, gate(()), 1)
            pc = end
        elif pc == end:
            if audit is not None:
                audit(node, len(stack), tgt, snapshots.pop(), tuple(tape))
            if not stack:
                pc = end + 1
            else:
                # Negative control only. The first forward child of the root
                # returns exactly once under this frame, with no runtime flag.
                if truncate_once and len(stack) == 1 and stack[0] == 0:
                    tape[tgt * m] &= ~1
                sample, code = divmod(stack.pop(), 2 * d)
                backwards, j = divmod(code, d)
                if backwards:
                    _scale(tape, tgt, p.inverse[sample], p)
                pc = sample * stride + (2 * d - j if backwards else j) + 1
        else:
            sample, stage = divmod(pc, stride)
            if stage == d:
                _grid(tape, tgt, neg, p, arity, gate, sample)
                pc += 1
                continue
            backwards = int(stage > d)
            j = 2 * d - stage if backwards else stage
            if j >= arity:
                pc += 1
                continue
            if not backwards:
                _scale(tape, _child(tgt, j, d), p.points[sample], p)
            stack.append(sample * 2 * d + backwards * d + j)
            if isinstance(nodes, dict) and len(stack) >= len(nodes):
                raise ValueError("cyclic input")
            if audit is not None:
                snapshots.append(tuple(tape))
            pc = 0
    result = p.decode(tape[d * m:])
    del tape[d * m:]
    return result


def costs(nodes, root, plan):
    """Invocation count and gate evaluations, including zero-weight grid terms."""
    memo = {}

    def visit(node):
        if node not in memo:
            children, _ = nodes[node]
            edges = tuple(visit(child) for child in children)
            n = plan.N
            memo[node] = (1 + 2 * n * sum(x for x, _ in edges),
                          (n << (len(edges) * plan.b)) + 2 * n * sum(y for _, y in edges)
                          if edges else 1)
        return memo[node]
    return visit(root)


def calls(nodes, root, plan):
    return costs(nodes, root, plan)[0]


def space(b, d, h, chunk=1, base=2):
    """Allocated state bits, including target, controller and grid counter."""
    m, _, n = _geometry(b, d, chunk)
    require(type(h) is int and h >= 0, "invalid height")
    if base == 2:
        bits = L(n + 1)
    else:
        bits = Plan(b, d, chunk, base).ring.bits
    return ((d + 1) * m * bits + d * b + h * L(2 * d * n)
            + L(h + 1) + L((2 * d + 1) * n + 2))


def block_space(t, k, chunk=1):
    require(type(t) is int and type(k) is int and 1 <= k <= t, "invalid block size")
    B = (t + k - 1) // k
    return B + space(2 * k + 1, 2, B - 1, chunk)


def chunks(b):
    """First width in every plateau of ceil(b / width)."""
    c = 1
    while c <= b:
        yield c
        q = (b - 1) // c
        if not q:
            break
        c = (b - 1) // q + 1


def optimum(t):
    require(type(t) is int and t >= 1, "invalid duration")
    best = (block_space(t, 1), 1, 1)
    for k in range(1, t + 1):
        if 5 * (2 * k + 1) >= best[0]:
            break
        for c in chunks(2 * k + 1):
            best = min(best, (block_space(t, k, c), k, c))
    return best


def crossover():
    t = 1
    while True:
        bits = optimum(t)[0]
        if bits < t:
            return t
        t = bits + 1


def evaluate_raw(nodes, root, plan, tape, audit=None):
    """Borrow arbitrary raw binary cells, even those outside an odd field.

    An odd field needs one extra clean flag per borrowed symbol for this adapter.
    The callback sees the canonical internal cells. Overflow flags never change
    while the machine is running.
    """
    r = plan.ring
    require(type(tape) is list and len(tape) == plan.d * plan.words and
            all(type(v) is int and 0 <= v < 1 << r.bits for v in tape), "bad raw cell")
    flags = 0
    if not r.binary:
        for i, v in enumerate(tape):
            if v >= r.size:
                flags |= 1 << i
                tape[i] -= r.size
    value = evaluate(nodes, root, plan, tape, audit)
    while flags:
        i = flags.bit_length() - 1
        tape[i] += r.size
        flags ^= 1 << i
    return value


def scalar_evaluate(nodes, root, b, d, modulus, tape, audit=None):
    """Division-free finite differences in the bare residue ring.

    A child translates selected bit lanes. Split each Boolean cardinal factor
    into a shifted and an unshifted term, then distribute. This deliberately
    pays a larger stack and replay price than the extension construction.
    """
    require(all(type(x) is int and x > 0 for x in (b, d, modulus)) and modulus >= 2,
            "invalid scalar parameters")
    require(type(tape) is list and len(tape) == d * b and
            all(type(x) is int and 0 <= x < modulus for x in tape), "bad scalar tape")
    mask = (1 << b) - 1
    tape.extend([0] * b)

    def add(node, depth, tgt, lanes, sign):
        if audit is not None:
            before = tuple(tape)
        children, gate = nodes[node]
        a = len(children)
        require(a <= d, "fan-in exceeds plan")
        for shifted in range(1 << (a * b)):
            for j, u in enumerate(children):
                selected = (shifted >> (b * j)) & mask
                if selected:
                    add(u, depth + 1, _child(tgt, j, d), selected, 1)
            for grid in range(1 << (a * b)):
                inputs = tuple((grid >> (b * j)) & mask for j in range(a))
                output = gate(inputs)
                require(type(output) is int and 0 <= output <= mask, "bad gate")
                weight = sign
                for z in range(a * b):
                    j, i = divmod(z, b)
                    x = tape[_child(tgt, j, d) * b + i]
                    one = (grid >> z) & 1
                    if (shifted >> z) & 1:
                        factor = x if one else 1 - x
                    else:
                        factor = -x if one else x
                    weight = (weight * factor) % modulus
                for i in range(b):
                    if (lanes & output) >> i & 1:
                        idx = tgt * b + i
                        tape[idx] = (tape[idx] + weight) % modulus
            for j in reversed(range(a)):
                selected = (shifted >> (b * j)) & mask
                if selected:
                    add(children[j], depth + 1, _child(tgt, j, d), selected, -1)
        if audit is not None:
            audit(node, depth, tgt, before, tuple(tape))

    add(root, 0, d, mask, 1)
    require(all(x in (0, 1) for x in tape[d * b:]), "scalar output not Boolean")
    result = sum(tape[d * b + i] << i for i in range(b))
    del tape[d * b:]
    return result


def balanced_space(b, d, h, m):
    """Optimum over arbitrary positive bit partitions into m symbols."""
    require(1 <= m <= b and d >= 1 and h >= 0, "invalid shape")
    u, r = divmod(b, m)
    n = 1 + d * ((m + r) * (1 << u) - m)
    return (d + 1) * m * L(n + 1) + d * b + h * L(2 * d * n) + L(h + 1) + L((2 * d + 1) * n + 2)


def balanced_optimum(t):
    """Return (bits, block width, limb count) for unrestricted partitions."""
    require(type(t) is int and t > 0, "invalid duration")
    best = (block_space(t, 1), 1, 3)
    for k in range(1, t + 1):
        b, B = 2 * k + 1, (t + k - 1) // k
        if 5 * b >= best[0]:
            break
        for m in range(1, b + 1):
            best = min(best, (B + balanced_space(b, 2, B - 1, m), k, m))
    return best


def _certificate(search, upper):
    # Forward leaps exclude earlier wins. Backward leaps certify a winning suffix.
    t = 1
    while search(t)[0] >= t:
        t = search(t)[0] + 1
    covers = [upper]
    while upper >= t:
        bits = search(upper)[0]
        if bits >= upper:
            break
        covers.append(bits)
        upper = bits
    return dict(first=t, opt=search(t), permanent=upper + 1, cover=covers)


def _tree_budget(r):
    best = min((space(r, 2, r, c), c) for c in chunks(r))
    return best, (r + 2) * r + r + 1


def _tests():
    # The same nonlinear DAG under different representations.
    total, scalar_total = 0, 0
    checks = 0
    for b, c, base, limbs in ((1, 1, 2, None), (2, 1, 2, None), (2, 2, 2, None),
                              (2, 1, 7, None), (2, 2, 65521, None), (2, 1, 4, None),
                              (2, 2, 8, None), (3, 1, 2, 2), (3, 1, 4, 2)):
        p = Plan(b, 2, c, base, limbs=limbs)
        mask = (1 << b) - 1
        nodes = {0: ((), lambda xs: mask), 1: ((), lambda xs: 1),
                 2: ((0, 1), lambda xs: ((xs[0] * xs[1]) ^ 1) & mask),
                 3: ((2, 0), lambda xs: (xs[0] + 3 * xs[1]) & mask)}
        reference = []
        for u in range(len(nodes)):
            children, fn = nodes[u]
            reference.append(fn(tuple(reference[v] for v in children)))
        # Largest grids use a single internal layer.
        root = 2 if b > 2 or base == 8 else 3
        count = [0]

        def audit(u, depth, tgt, before, after):
            i, j = tgt * p.words, (tgt + 1) * p.words
            require(before[:i] + before[j:] == after[:i] + after[j:], "dirty return")
            val = p.encode(reference[u])
            plus = tuple(p.ring.add(x, y) for x, y in zip(before[i:j], val))
            minus = tuple(p.ring.sub(x, y) for x, y in zip(before[i:j], val))
            require(after[i:j] in ((plus, minus) if depth else (plus,)), "bad translation")
            count[0] += 1

        for seed in (0, 1, 23):
            cell_mask = (1 << p.ring.bits) - 1
            dirty = [cell_mask if not seed else ((i + 29) * seed) & cell_mask
                     for i in range(p.d * p.words)]
            initial = tuple(dirty)
            result = evaluate_raw(nodes, root, p, dirty, audit)
            require(result == reference[root] and tuple(dirty) == initial, "raw restore")
            checks += 1
        require(count[0] == 3 * calls(nodes, root, p), "wrong number of calls")
        total += count[0]
    # Exhaust all borrowed pairs on every Boolean binary truth table and input.
    for modulus in (2, 3, 4, 8):
        def observe(u, depth, tgt, before, after):
            nonlocal scalar_total
            require(before[:tgt] + before[tgt+1:] == after[:tgt] + after[tgt+1:],
                    "scalar interference")
            scalar_total += 1

        for table in range(16):
            for x in range(4):
                gates = {0: ((), lambda xs: x & 1), 1: ((), lambda xs: x >> 1),
                         2: ((0, 1), lambda xs: (table >> (xs[0] + 2 * xs[1])) & 1)}
                for a in range(modulus):
                    for bval in range(modulus):
                        dirty = [a, bval]
                        got = scalar_evaluate(gates, 2, 1, 2, modulus, dirty, observe)
                        require(got == (table >> x) & 1 and dirty == [a, bval], "scalar truth table")
                        checks += 1
    # A nonconstant leaf and constant parent isolate corruption of the borrow.
    g = {0: ((), lambda xs: 1), 1: ((0,), lambda xs: 1)}
    tape = [2]
    p = Plan(1, 1)
    require(evaluate(g, 1, p, tape) == 1 and tape == [2], "control")
    require(evaluate(g, 1, p, tape, truncate_once=True) == 1 and tape == [3], "lossy null")
    return dict(roots=checks, line_returns=total, scalar_returns=scalar_total,
                truncated=[2, tape[0]])


def _budgets():
    first = _certificate(optimum, 65536)
    second = _certificate(balanced_optimum, 16384)
    require(first["first"] == second["first"] == first["permanent"] ==
            second["permanent"] == crossover() == 793, "crossover certificate")
    for r in range(1, 65):
        (bits, _), dfs = _tree_budget(r)
        require((bits < dfs) == (r >= 15), "tree crossover")
    for t in range(1, 41):
        brute = min((block_space(t, k, c), k, c)
                    for k in range(1, t + 1) for c in range(1, 2 * k + 2))
        require(optimum(t) == brute, "pruning")
    return dict(fixed=first, partitions=second, tree_14=_tree_budget(14),
                tree_15=_tree_budget(15), fixed_10000=optimum(10000),
                balanced_10000=balanced_optimum(10000),
                multilinear_10000=min((block_space(10000, k), k) for k in range(1, 10001)))


def demo():
    return dict(arithmetic=_tests(), budgets=_budgets(),
                blocks=williams_blocks.demo(sys.modules[__name__]))


if __name__ == "__main__":
    print(json.dumps(demo(), sort_keys=True, separators=(",", ":")))
