"""Explicit reversible factorizations of two small arithmetic circuits."""

import itertools
import random
import sys
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "engine"))
import core
import fold
from gadgets import cube

sys.path.insert(0, str(HERE.parent / "special"))
from hwb import elim, reduce


def fprenorm():
    """The controlled shifts are AB and BC, with A,B,C involutions.
    The permuted output lists of input indices are (1,2,3,4,5,6,0)
    and (2,3,4,5,6,1,0). Fuse the contiguous controlled copies of B
    into one copy controlled by the XOR of the original controls.
    """
    name = "fprenorm"
    wires, _ = core.reference(name)
    q, r, a, b, c, x, y, z, w, t = range(10)
    payload = [a, b, c, x, y, z, w]
    ops = []

    def cx(i, j):
        ops.append(("CNOT", i, j))

    ops.append(("X", t))
    cx(x, t)

    # Shift the inclusion-exclusion cube by successive read-only
    # parities y and y+z to cancel one odd term per boundary.
    def prefix(control, target, start, end=None):
        terms = Counter()
        cube(terms, 1 << t, 1 << control, 1 << target, start)
        del terms[start]
        if end is not None:
            del terms[end]
        h = [("H", target)]
        ops.extend(h + core.phase(10, terms, 0) + h)

    yz = (1 << y) ^ (1 << z)
    prefix(y, q, 0, 1 << y)
    cx(q, t)
    prefix(z, r, 1 << y, yz)
    cx(r, t)
    # Both controls receive the same update. Store their XOR during it.
    cx(q, r)
    prefix(w, q, yz)
    cx(q, r)

    def reflect(control, pairs, extra=(), skip=None):
        gates = [(control, payload[i], payload[j]) for i, j in pairs]
        for _, i, j in gates:
            cx(j, i)
        allg = gates + list(extra)
        h = [("H", k) for i, j, k in allg]
        # The XOR of the first factors is the last cube anchor.
        # An invertible change of basis on the four products of A
        # makes that XOR equal r. The dual change preserves their sum.
        first = [1 << j for i, j, k in allg]
        second = [1 << k for i, j, k in allg]
        if extra:
            for i in range(len(first) - 1):
                first[-1] ^= first[i]
                second[i] ^= second[-1]
        anchor = 0
        terms = Counter()
        for u, v in zip(first, second):
            cube(terms, 1 << control, u, v, anchor)
            anchor ^= u
        # Final r and q+r from A meet the initial controls of C
        # and B respectively. Carry them as a Clifford correction.
        if extra:
            del terms[1 << r], terms[(1 << r) ^ (1 << q)]
        if skip is not None:
            terms[1 << control] += skip
        ops.extend(h + core.phase(10, terms, 0) + h)
        for _, i, j in gates:
            cx(j, i)

    reflect(q, [(1, 6), (2, 5), (3, 4)], [(q, r, t)])
    cx(q, r)
    reflect(r, [(0, 6), (1, 5), (2, 4)], skip=-1)
    cx(q, r)
    reflect(r, [(0, 4), (1, 3)], skip=1)
    core.write(name, wires, ops, HERE / "out" / (name + ".qc"))


# Each word names one gate. X, CNOT and CCX have lengths 1, 2 and 3.
# The last letter is the target. Map by position to .v in the input.
MOD = "abucvdwestz"
WORDS = (
    "bcv v d w vdw ewt zts vdw v "
    "a b abu a b bu u ucv bu v vdw "
    "swe vsd sd vdw sd w v "
    "ucv usc u a b abu a b d a asb a sa zts"
).split()


def repair(seed):
    """Solve for a network of Clifford signs that fixes all 2048 paths.

    The four selector phases inside the Hadamards give (-i)^(ab)
    times CCX. Conjugating by the S gates leaves (-1)^(abt) on input.
    Two of the sixteen gates (2,8) use exact CCX. For the rest, express
    the accumulated exponent as a sum of Z and CZ terms at cut points.
    """
    n = len(MOD)
    one = (1 << (1 << n)) - 1
    state = {
        wire: sum(1 << j for j in range(1 << n) if j >> i & 1)
        for i, wire in enumerate(MOD)
    }
    terms = []
    total = i = 0
    for word in WORDS + [""]:
        if len(word) == 1:
            state[word] ^= one
            continue
        if len(word) == 2:
            state[word[1]] ^= state[word[0]]
            continue
        # Keep two blocks intact, and allow w to stay in the X basis.
        if i not in (3, 9):
            for a, b in itertools.combinations_with_replacement(state, 2):
                if 4 < i <= 7 and "w" in (a, b):
                    continue
                terms.append((state[a] & state[b], (i, a, b)))
        if not word:
            break
        a, b, t = word
        if i not in (2, 8):
            total ^= state[a] & state[b] & state[t]
        state[t] ^= state[a] & state[b]
        i += 1
    # Break ties between Clifford repairs reproducibly. The order of
    # pivots affects CNOT count and available depth after phase folding.
    random.Random(seed).shuffle(terms)
    terms.sort(key=lambda x: x[1][1] != x[1][2])
    rem, support = reduce(total, 0, elim(terms))
    if rem:
        raise ValueError("non-Clifford residual")
    signs = [[] for _ in range(i + 1)]
    for idx in core.bits(support):
        pos, a, b = terms[idx][1]
        signs[pos].extend([("Z", a)] if a == b else core.cz(a, b))
    return signs


def phase_letters(terms):
    for name, *args in core.phase(len(MOD), terms, steps=0):
        yield (name, *(MOD[i] for i in args))


def mod_gates(seed):
    signs = repair(seed)
    i = 0
    for word in WORDS:
        if len(word) == 1:
            yield ("X", word)
            continue
        if len(word) == 2:
            yield ("CNOT", *word)
            continue
        yield from signs[i]
        a, b, t = word
        if i in (2, 8):
            # Shift the exact cube by the next Fourier selector. For
            # ewt -> zts, t has to return to the Z basis before zts.
            # For swe -> vsd the full phase polynomials can be combined.
            selector = "s" if i == 2 else "d"
            x, y, z, p = (1 << MOD.index(k) for k in word + selector)
            terms = Counter()
            cube(terms, x, y, z, p)
            yield ("S*", selector)
            yield ("H", selector)
            yield ("H", t)
            if i == 8:
                v = 1 << MOD.index("v")
                terms.update({p: 1, p ^ v: -1, p ^ x: -1, p ^ x ^ v: 1})
            yield from phase_letters(terms)
            yield ("H", t)
            if i == 8:
                yield ("H", selector)
                yield ("S", selector)
        elif i != 9:
            if i not in (3, 7):
                yield ("S*", t)
                yield ("H", t)
            for w, gate in zip([a, b, a, b], ["T", "T*", "T", "T*"]):
                yield (gate, t)
                yield ("CNOT", w, t)
            if i != 4:
                yield ("H", t)
                yield ("S", t)
        i += 1
    yield from signs[i]


def mod_red():
    """Compute s, then implement the conditional data updates.

    After zts the data updates all depend on s. Temporary values can
    therefore use their s=1 form unconditionally if restored for s=0.
    In particular, write U=1+u+(1+a)(1+b). Change v+bc into v+cU
    by adding c(b+U). To recover w after both swe and vsd, use
    v(d+sv+s)=vd on the wires at the start of those two gates.
    """
    name = "mod_red_21"
    wires, _ = core.reference(name)
    choices = []
    for seed in (1, 9, 28, 32):
        gates = [(g, *(MOD.index(k) for k in args)) for g, *args in mod_gates(seed)]
        gates = fold.refine(len(wires), fold.simplify(gates), 8)
        choices.append(gates)
    gates = min(choices, key=lambda g: core.metrics(len(wires), g))
    core.write(name, wires, gates, HERE / "out" / (name + ".qc"))


if __name__ == "__main__":
    (HERE / "out").mkdir(exist_ok=True)
    fprenorm()
    mod_red()
