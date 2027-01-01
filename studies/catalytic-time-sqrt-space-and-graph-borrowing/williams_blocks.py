"""Implicit Williams block graph for a two-sided, two-tape binary machine.

The compact graph consists of B candidate control bits. Accessing a node
rescans these bits. The direct trace and dynamic programming modes are
diagnostic oracles. Supplying core selects catalytic tree expansion.
"""


def _check(x, k, B):
    if any(type(v) is not int for v in (x, k, B)) or x < 0 or k < 1 or B < 1:
        raise ValueError("require nonnegative input and positive block dimensions")


def _physical(x, k, B):
    """Execute individual cell transitions on independent sparse tapes."""
    _check(x, k, B)
    mem = ({}, {})
    pos = [0, 0]
    delta = [1, 1]
    code = q = 0
    for step in range(k * B):
        i, j = pos
        a = mem[0].get(i, (x >> i) & 1 if i >= 0 else 0)
        b = mem[1].get(j, 0)
        mem[0][i] = a ^ q ^ 1
        mem[1][j] = a ^ b
        q ^= a ^ b
        boundary = (step + 1) % k == 0
        if boundary:
            code |= q << (step // k)
        for head in range(2):
            if boundary and head == q:
                delta[head] *= -1
            else:
                pos[head] += delta[head]
    answer = 0
    for head, end in enumerate((i, j)):
        start = (end // k) * k
        for r in range(k):
            answer |= mem[head][start + r] << (head * k + r)
    return (code, answer), pos, delta, mem


def direct(x, k, B):
    """Return the true movement code and the last updated pair of blocks."""
    return _physical(x, k, B)[0]


class BlockGraph:
    """One vertex per time block, with at most two earlier time parents."""

    def __init__(self, x, k, B, code):
        _check(x, k, B)
        if type(code) is not int or code < 0 or code.bit_length() > B:
            raise ValueError("candidate is not a B-bit word")
        self.x, self.k, self.B, self.code = x, k, B, code

    def bit(self, i):
        return (self.code >> i) & 1

    def source(self, head, j):
        """Block coordinate, orientation and latest preceding writer (-1 for input)."""
        z, direction = 0, 1
        for i in range(j):
            if head == self.bit(i):
                direction = -direction
            else:
                z += direction
        place, turn = z, direction
        for i in range(j - 1, -1, -1):
            if head == self.bit(i):
                turn = -turn
            else:
                place -= turn
            if place == z:
                return z, direction, i
        return z, direction, -1

    def __getitem__(self, j):
        if not 0 <= j < self.B:
            raise IndexError(j)
        k = self.k
        mask = (1 << k) - 1
        bad = 1 << (2 * k)
        z, u, p = self.source(0, j)
        _, v, r = self.source(1, j)
        parents = tuple(i for i in (p, r) if i >= 0)
        initial = (self.x >> (z * k)) & mask if p < 0 and z >= 0 else 0

        def transition(xs):
            # Total on the full Boolean cube, including noncanonical failures.
            if any(w & bad for w in xs):
                return bad
            a = xs[0] & mask if p >= 0 else initial
            b = (xs[-1] >> k) & mask if r >= 0 else 0
            q = self.bit(j - 1) if j else 0
            out = 0
            for step in range(k):
                left = step if u > 0 else k - 1 - step
                right = step if v > 0 else k - 1 - step
                s, t = (a >> left) & 1, (b >> right) & 1
                out |= (s ^ q ^ 1) << left
                out |= (s ^ t) << (right + k)
                q ^= s ^ t
            return out if q == self.bit(j) else bad

        return parents, transition


def trial(x, k, B, code, core=None, tape=None, audit=None, *, chunk=1):
    """Evaluate a single movement hypothesis. Failure is exactly 1 << (2*k)."""
    graph = BlockGraph(x, k, B, code)
    if core is None:
        if tape is not None or audit is not None:
            raise ValueError("tape and audit require the catalytic evaluator")
        values = []
        for j in range(B):
            parents, transition = graph[j]
            values.append(transition(tuple(values[p] for p in parents)))
        return values[-1]
    plan = core.Plan(2 * k + 1, 2, chunk=chunk)
    if tape is None:
        tape = [plan.size - 1] * (2 * plan.words)
    return core.evaluate(graph, B - 1, plan, tape, audit=audit)


def solve(x, k, B, core=None, tape=None, audit=None, *, chunk=1):
    """Increment the movement word until all local checks pass."""
    _check(x, k, B)
    for code in range(1 << B):
        root = trial(x, k, B, code, core, tape, audit, chunk=chunk)
        if root < 1 << (2 * k):
            return code, root
    raise ArithmeticError("no consistent movement word")


def final_block(x, k, B, code, head, z, core=None, tape=None, audit=None, *, chunk=1):
    """Read a final tape block by replaying only up to its last writer after validation."""
    if head not in (0, 1) or type(z) is not int:
        raise ValueError("expected tape 0 or 1 and integer block coordinate")
    root = trial(x, k, B, code, core, tape, audit, chunk=chunk)
    if root >= 1 << (2 * k):
        raise ValueError("inconsistent movement word")
    graph = BlockGraph(x, k, B, code)
    mask = (1 << k) - 1
    for j in range(B - 1, -1, -1):
        if graph.source(head, j)[0] == z:
            if j + 1 < B:
                prefix = code & ((1 << (j + 1)) - 1)
                root = trial(x, k, j + 1, prefix, core, tape, audit, chunk=chunk)
            return (root >> (head * k)) & mask
    return ((x >> (z * k)) & mask) if head == 0 and z >= 0 else 0


def _check_configuration(x, k, B):
    (code, _), positions, directions, memory = _physical(x, k, B)
    graph = BlockGraph(x, k, B, code)
    for head in (0, 1):
        z, direction, _ = graph.source(head, B)
        cell = z * k + (k - 1 if direction < 0 else 0)
        if cell != positions[head] or direction != directions[head]:
            raise ArithmeticError("head reconstruction failed")
        for z in range(-B, B + 1):
            expected = 0
            for j in range(k):
                i = z * k + j
                initial = (x >> i) & 1 if head == 0 and i >= 0 else 0
                expected |= memory[head].get(i, initial) << j
            if final_block(x, k, B, code, head, z) != expected:
                raise ArithmeticError("final tape mismatch")
    return 2 * (2 * B + 1)


def demo(core=None):
    """Exhaust movement words on small traces, stress long traces, run a revisit."""
    trials = traces = blocks = 0
    for k in range(1, 5):
        for B in range(1, 7):
            for x in range(16):
                correct, expected = direct(x, k, B)
                for code in range(1 << B):
                    result = trial(x, k, B, code)
                    if result != (expected if code == correct else 1 << (2 * k)):
                        raise ArithmeticError((x, k, B, code, result))
                    trials += 1
                traces += 1
                blocks += _check_configuration(x, k, B)
    for k in (1, 5, 12):
        for B in (37, 128):
            x = ((1 << (k * B)) - 1) // 3
            code, expected = direct(x, k, B)
            if trial(x, k, B, code) != expected:
                raise ArithmeticError("long trace mismatch")
            if trial(x, k, B, code ^ 1) != 1 << (2 * k):
                raise ArithmeticError("false code was accepted")
            trials += 2
            traces += 1
    x, k, B = 0, 1, 4
    expected = direct(x, k, B)
    parents, _ = BlockGraph(x, k, B, expected[0])[B - 1]
    if parents != (2, 0):
        raise ArithmeticError("missing nonlocal revisit")
    dirty = [7, 5, 3, 1, 4, 6] if core is not None else None
    saved = None if dirty is None else tuple(dirty)
    actual = solve(x, k, B, core, dirty)
    if actual != expected or (dirty is not None and tuple(dirty) != saved):
        raise ArithmeticError("block tree evaluation or tape restoration failed")
    # Two cells per block make the reversed scan distinguishable.
    x, k, B = 1, 2, 2
    dirty = [15, 1, 2, 4, 8, 10, 11, 12, 13, 14] if core is not None else None
    saved = None if dirty is None else tuple(dirty)
    reversed_scan = solve(x, k, B, core, dirty)
    if reversed_scan != direct(x, k, B) or (dirty is not None and tuple(dirty) != saved):
        raise ArithmeticError("reversed scan or tape restoration failed")
    return dict(traces=traces, trials=trials, readbacks=blocks, revisit=parents, solution=actual,
                reversed_scan=reversed_scan, catalytic=core is not None)


if __name__ == "__main__":
    import json

    print(json.dumps(demo(), sort_keys=True))
