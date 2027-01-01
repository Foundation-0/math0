"""Black-box cross-checks with independent expected values and budget enumeration.

No reference computation uses the measured evaluator's arithmetic, schedule,
graph builder, shape optimizer or transition function.
"""
import itertools
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import catalytic_sqrt_space as tree
import catalytic_graph_inference as graph
import williams_blocks as blocks


def check(ok, label):
    if not ok:
        raise RuntimeError(label)


def budget(k, B, widths):
    # Explicitly count the available codes of each control field.
    D = sum(2 * ((1 << w) - 1) for w in widths)
    q = 2
    while q - 1 <= D:
        q *= 2
    registers = 3 * len(widths) * (q.bit_length() - 1)
    frame = (4 * (D + 1) - 1).bit_length()
    pc = (5 * (D + 1) + 1).bit_length()
    return registers + (B - 1) * (frame + 1) + (B - 1).bit_length() + 1 + pc + 4 * k + 2


def threshold():
    best = [None, None]
    cases = 0
    for k in range(1, 80):  # 5(2k+1) >= 805 bits thereafter
        b = 2 * k + 1
        for c in range(1, b + 1):
            spans = [min(c, b - i) for i in range(0, b, c)]
            spread = [(b + j) // c for j in range(c)]
            for model, widths in enumerate((spans, spread)):
                # Every duration in a block-count interval has the same price.
                for B in range(1, 2 + 792 // k):
                    last = min(792, k * B)
                    cost = budget(k, B, widths)
                    if (B - 1) * k < last:
                        check(cost >= last, "early win")
                    if (B - 1) * k < 793 <= B * k:
                        row = (cost, k, c)
                        if best[model] is None or row < best[model]:
                            best[model] = row
                    cases += 1
    check(best == [(792, 21, 5), (792, 21, 9)], "expected threshold")
    check(tree.optimum(793) == best[0] and tree.balanced_optimum(793) == best[1],
          "optimizer mismatch")
    for t in (1, 2, 19, 37):
        direct = min((budget(k, (t + k - 1) // k,
                             [min(c, 2*k+1-i) for i in range(0, 2*k+1, c)]), k, c)
                     for k in range(1, t + 1) for c in range(1, 2*k+2))
        check(tree.optimum(t) == direct, "small optimizer mismatch")
    return cases


def trace(x, k, B):
    # Direct block traversal using global cell coordinates in a set of one bits.
    one = {(0, j) for j in range(x.bit_length()) if (x >> j) & 1}
    loc = [0, 0]
    stride = [1, 1]
    history = []
    state = 0
    for _ in range(B):
        for step in range(k):
            cells = [(a, loc[a] * k + (step if stride[a] == 1 else k - 1 - step))
                     for a in (0, 1)]
            a, b = (int(cell in one) for cell in cells)
            one.difference_update(cells)
            if a == state:
                one.add(cells[0])
            if a != b:
                one.add(cells[1])
                state = 1 - state
        history.append(state)
        ends = tuple(loc)
        stride[state] = -stride[state]
        loc[1 - state] += stride[1 - state]
    return (sum(s << j for j, s in enumerate(history)),
            sum(1 << (j + k * a) for a in (0, 1) for j in range(k)
                if (a, ends[a] * k + j) in one))


def verify():
    seed = 9182371
    returns = {}
    roots = trials = 0

    def draw(mask):
        nonlocal seed
        seed = (seed * 48271) % 2147483647
        return seed & mask

    def observer(width):
        def watch(u, depth, target, before, after):
            returns[depth] = returns.get(depth, 0) + 1
            check(len(before) == len(after), "loss of cells")
            check(all(v == after[i] for i, v in enumerate(before) if i // width != target),
                  "cross-register change")
        return watch

    for base, b, c in ((2, 1, 1), (2, 2, 1), (2, 2, 2), (4, 1, 1), (8, 1, 1),
                       (17, 2, 2), (65521, 1, 1)):
        mask = (1 << b) - 1
        plan = tree.Plan(b, 2, c, base)
        width = (b + c - 1) // c
        word = (1 << (plan.size - 1).bit_length()) - 1
        for a in range(6):
            left, right = draw(mask), draw(mask)
            lut = [draw(mask) for _ in range(1 << (2 * b))]
            first = lut[left + (right << b)]
            want = lut[first + (left << b)]
            gate = lambda xs: lut[xs[0] + (xs[1] << b)]
            dag = {0: ((), lambda xs: left), 1: ((), lambda xs: right),
                   2: ((0, 1), gate), 3: ((2, 0), gate)}
            raw = [word if a == 0 else (word if i & 1 else 0) if a == 1 else draw(word)
                   for i in range(2 * width)]
            old = tuple(raw)
            actual = tree.evaluate_raw(dag, 3, plan, raw, observer(width))
            check(want == actual and tuple(raw) == old, "line trial")
            scalar = [draw(255) for _ in range(2 * b)]
            old = tuple(scalar)
            actual = tree.scalar_evaluate(dag, 3, b, 2, 256, scalar, observer(b))
            check(want == actual and tuple(scalar) == old, "scalar trial")
            roots += 2
    for k, B in ((1, 3), (2, 2)):
        b = 2*k+1
        for x in range(1 << (k * B)):
            code, payload = trace(x, k, B)
            check(blocks.direct(x, k, B) == (code, payload), "trace discrepancy")
            for guess in range(1 << B):
                original = tuple(draw(7 if k == 1 else 15) for _ in range(2*b))
                tape = list(original)
                out = blocks.trial(x, k, B, guess, tree, tape, observer(b))
                check(out == (payload if guess == code else 1 << (2*k)), "guess")
                check(tuple(tape) == original, "trace damaged tape")
                trials += 1
    # Independently reconstruct every last row for a two-key domain.
    seen = set()
    alphabet = list(itertools.product(("put", "drop", "clear", "skip"), range(2), (0,), range(2)))
    for events in itertools.product(alphabet, repeat=2):
        rows = []
        for i in range(2):
            v = 2
            for op, u, _, obj in events:
                if u == i:
                    if op == "put":
                        v = obj
                    if op == "clear" or (op == "drop" and obj == v):
                        v = 2
            rows.append(v)
        seen.add(tuple(rows))
        for i in range(2):
            args = (2, 1, events, i, (0,))
            dag, root, b, d, h = graph.compile_graph(*args)
            check((b, d) == (2, 1) and h <= 2, "row geometry")
            tape = [3, 2]
            check(graph.infer(*args, tape, observer(2)) == rows[i] and tape == [3, 2],
                  "row mismatch")
    check(len(seen) == graph.state_count(2, 1, 2) == 9, "count")
    for h in range(1, 21):
        for w in (3, 8, 16, 32):
            x, y = graph.cliff(h, w)
            check(x == (0,) * h + (1,), "clean shear")
            for j in range(h + 1):
                check((y[j] - x[j]) % 2**w == (-((-2)**(h-j))) % 2**w, "cliff")
    return dict(roots=roots, tape_trials=trials, returns=returns, one_hop_queries=512,
                tables=len(seen), precision_pairs=80, interval_checks=threshold())


if __name__ == "__main__":
    print(json.dumps(verify(), sort_keys=True, separators=(",", ":")))
