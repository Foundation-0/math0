"""Differential tests for the native tree kernel using exact rational messages."""

import itertools
import math
import subprocess
import sys
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
SUM, MAX, LOG = range(3)


@dataclass(frozen=True)
class Node:
    parent: int
    local: tuple[int, ...]
    table: tuple[tuple[int, ...], ...]


def make_tree(op, cards, fanout, seed):
    """Order nodes from leaves to root. The root contracts to a dummy state."""
    n = len(cards)
    vertices = []
    for i, rows in enumerate(cards):
        parent = n - 1 - (n - i - 2) // fanout
        cols = cards[parent] if parent < n else 1
        key = seed * 19 + i * 29
        if op == LOG:
            local = tuple(((key + 7 * r) % 17 - 8) * 2**38 for r in range(rows))
            table = tuple(tuple(((key + 3 * r + 5 * c + r * c) % 23 - 11) * 2**36 + c
                                for c in range(cols)) for r in range(rows))
        elif n <= 7:
            local = tuple(1 + (key + r) % 3 for r in range(rows))
            table = tuple(tuple((key + 3 * r + c + r * c) % 4
                                for c in range(cols)) for r in range(rows))
        else:
            # Sparse transitions bound the integer growth even for deep trees.
            local = tuple(1 + int(i % 17 == 0 and r == 0) for r in range(rows))
            table = tuple(tuple(int((r - c - key) % rows <= int(i % 11 == 0))
                                for c in range(cols)) for r in range(rows))
        if parent == n:
            table = ((0 if op == LOG else 1,),) * rows
        vertices.append(Node(parent, local, table))
    return vertices


def fixtures(op):
    widths = (1, 2, 3, 4, 5, 7, 8, 9, 13, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128)
    for rows, cols in itertools.product((1, 2, 3, 5, 8, 13, 31), widths):
        yield make_tree(op, [rows, cols], 1, rows * cols)
    for n, fanout in itertools.product((1, 3, 4, 7, 12, 16, 32, 60, 96, 128), (1, 2, 5)):
        cards = [2 + (3 * i + n) % 4 for i in range(n)] if n <= 7 else [3 + fanout] * n
        yield make_tree(op, cards, fanout, n + fanout)

    # Deep chains with full-width SIMD blocks and a scalar tail at every link.
    for depth, width in ((60, 9), (128, 17)):
        yield make_tree(op, [width] * depth, 1, depth)

    # Explicit ties, exact signed bounds and high halves of either operand.
    width = 19
    zeros = (0,) * width
    if op == LOG:
        for x in (-2**63, -2**39, 2**63 - 1):
            yield [Node(1, (x, x), (zeros, zeros)), Node(2, zeros, ((0,),) * width)]
    else:
        root = Node(2, (1,) + (0,) * (width - 1), ((1,),) * width)
        yield [Node(1, (1, 1), (zeros, zeros)), root]
        yield [Node(1, (2**63 - 1,), ((1,) * width,)), root]
        wide = tuple(2**41 + 3 * i + 1 for i in range(width))
        small = tuple(42 + i for i in range(width))
        high_bit = tuple(2**31 + i for i in range(width))
        yield [Node(1, (49, 2**41 + 7, 2**31 - 1), (wide, small, high_bit)), root]


def serialize(op, tree):
    fields = [op, len(tree), *(len(vertex.local) for vertex in tree)]
    for vertex in tree:
        fields.extend((vertex.parent, *vertex.local))
        fields.extend(itertools.chain.from_iterable(vertex.table))
    return " ".join(map(str, fields))


def joint(op, tree, state):
    values = []
    for vertex, r in zip(tree, state):
        c = state[vertex.parent] if vertex.parent < len(tree) else 0
        values.extend((vertex.local[r], vertex.table[r][c]))
    return sum(values) if op == LOG else math.prod(values)


def oracle(op, tree):
    """Evaluate each destination separately. Keep denominators through the tree."""
    messages, scales, pointers, result = [], [], [], []
    for i, vertex in enumerate(tree):
        children = [j for j, child in enumerate(tree) if child.parent == i]
        local_scale = 1 if op == LOG else 8
        edge_scale = 1 if op == LOG or vertex.parent == len(tree) else 16
        scale = local_scale * edge_scale * math.prod(scales[j] for j in children)
        scales.append(scale)
        cavity = []
        for r, x in enumerate(vertex.local):
            inputs = [messages[j][r] for j in children]
            cavity.append(x + sum(inputs) if op == LOG else Fraction(x, local_scale) * math.prod(inputs))
        msg, arg = [], []
        for column in zip(*vertex.table):
            if op == LOG:
                choices = [x + y for x, y in zip(cavity, column)]
            else:
                choices = [x * Fraction(y, edge_scale) for x, y in zip(cavity, column)]
            value = sum(choices) if op == SUM else max(choices)
            msg.append(value)
            raw = value * scale
            if raw.denominator != 1 or not -(2**63) <= raw < 2**63:
                raise ArithmeticError("fixture outside the exact integer domain")
            result.append(int(raw))
            if op != SUM:
                arg.append(choices.index(value))
        messages.append(msg)
        pointers.append(arg)
        result.extend(arg)

    score = int(messages[-1][0] * scales[-1])
    if op != SUM:
        state = [0] * (len(tree) + 1)
        for i in reversed(range(len(tree))):
            state[i] = pointers[i][state[tree[i].parent]]
        result.extend(state[:-1])
        if joint(op, tree, state) != score:
            raise ValueError("traceback did not attain the optimum")

    cards = [len(vertex.local) for vertex in tree]
    exhaustive = math.prod(cards) <= 512
    if exhaustive:
        states = itertools.product(*(range(k) for k in cards))
        exact = (sum if op == SUM else max)(joint(op, tree, s) for s in states)
        if exact != score:
            raise ValueError("rational oracle disagrees with exhaustive enumeration")
    return result, exhaustive


def invalid_inputs(exe):
    # One scalar node of mass one with a dummy destination.
    valid = b"1 0 1 1 1 1 1"
    attacks = (
        b"0" * 24 + valid, b"1\x00x" + valid[1:],
        valid + b" 0", valid[:-1], b"1 0 1 1 0 1 1",
        b"1 1 1 1 1 -1 1", b"1 2 1 1 1 9223372036854775807 1",
    )
    for payload in attacks:
        proc = subprocess.run([str(exe)], input=payload, capture_output=True, timeout=10)
        if proc.returncode != 1 or not proc.stderr.startswith(b"native check failed"):
            raise RuntimeError(f"bad native rejection for {payload!r}: {proc.stderr!r}")
    return len(attacks)


def main():
    if len(sys.argv) == 1:
        exe = ROOT / "build" / "bp-check"
        inputs = [ROOT / "native.mk", *(ROOT / "csrc" / f for f in ("bp.h", "bp.c", "check.c"))]
        if not exe.is_file() or any(p.stat().st_mtime_ns > exe.stat().st_mtime_ns for p in inputs):
            subprocess.run(["make", "-s", "-f", "native.mk", "native"], cwd=ROOT, check=True)
    elif len(sys.argv) == 2:
        exe = Path(sys.argv[1]).resolve()
    else:
        raise SystemExit("usage: native.py [native-check-executable]")
    rejected = invalid_inputs(exe)
    tests = [(op, tree) for op in (SUM, MAX, LOG) for tree in fixtures(op)]
    payload = [str(len(tests)), *(serialize(op, tree) for op, tree in tests)]
    proc = subprocess.run([str(exe)], text=True, input="\n".join(payload) + "\n",
                          stdout=subprocess.PIPE, check=True, timeout=60)
    lines = proc.stdout.splitlines()
    paths = lines.pop(0).split()
    if paths not in (["auto", "scalar"], ["auto", "scalar", "avx2"],
                     ["auto", "scalar", "avx512f"], ["auto", "scalar", "avx2", "avx512f"]):
        raise ValueError(f"invalid dispatch report {paths}")
    if len(lines) != len(tests) * len(paths):
        raise ValueError("missing or extra native results")
    fields, exhaustive, steps = 0, 0, 0
    for case, (op, tree) in enumerate(tests):
        expected, brute = oracle(op, tree)
        fields += len(expected)
        exhaustive += brute
        steps += len(tree)
        for index, isa in enumerate(paths):
            actual = list(map(int, lines[case * len(paths) + index].split()))
            if actual != expected:
                field = next(i for i, (x, y) in enumerate(itertools.zip_longest(actual, expected))
                             if x != y)
                raise ValueError(f"native mismatch at case {case}, ISA {isa}, field {field}")
    print(f"native: {len(tests)} trees ({exhaustive} enumerated), {steps} updates, "
          f"{fields} exact integers per path, {rejected} rejections, paths={','.join(paths)}, 0 mismatches")


if __name__ == "__main__":
    main()
