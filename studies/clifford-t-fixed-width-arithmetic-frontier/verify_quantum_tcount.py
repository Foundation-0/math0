"""Independent exact checker. No imports from any synthesizer or older verifier."""

import gzip
import hashlib
import itertools
import json
import re
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parent
ANGLES = {"t": 1, "tdg": 7, "s": 2, "sdg": 6, "z": 4}
ARITY = {**dict.fromkeys((*ANGLES, "h", "x"), 1), "cx": 2, "cz": 2, "ccx": 3, "ccz": 3}
COM = "qcla_com_7"
ADD = "qcla_adder_10"


def need(good, message):
    if not good:
        raise RuntimeError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def pinned(path, sha):
    data = (ROOT / path).read_bytes()
    need(digest(data) == sha, "SHA-256 mismatch " + str(path))
    return data.decode("ascii")


def valid(n, gates, physical=False):
    need(n > 0 and gates, "empty program")
    for op, *q in gates:
        need(
            op in ARITY
            and ARITY[op] == len(q) == len(set(q))
            and all(type(i) == int and 0 <= i < n for i in q),
            "invalid gate " + str((op, q)),
        )
        if physical:
            need(op in ANGLES or op in ("x", "h", "cx"), "undecomposed gate")


def read_qc(src):
    src = re.sub(r"#.*", "", src)
    top, body = src.split("BEGIN")
    body, tail = body.split("END")
    header = [line.split() for line in top.splitlines() if line.strip()]
    wires = header[0][1:]
    need(
        not tail.strip()
        and header[0][0] == ".v"
        and len(set(wires)) == len(wires)
        and all(k in (".i", ".o") and set(v) <= set(wires) for k, *v in header[1:]),
        "QC header",
    )
    gates = []
    for line in body.splitlines():
        if not line.strip():
            continue
        k, *w = line.split()
        if k in ("Z", "Zd"):
            op = {1: "z", 2: "cz", 3: "ccz"}[len(w)]
        elif k == "tof":
            op = {1: "x", 2: "cx", 3: "ccx"}[len(w)]
        else:
            op = {"X": "x", "H": "h", "S": "s", "S*": "sdg", "T": "t", "T*": "tdg"}[k]
        gates.append((op, *(wires.index(a) for a in w)))
    valid(len(wires), gates)
    return wires, gates


def qasm(src, macros=None):
    # Restricted OpenQASM 2 grammar. Consume every token including macro bodies.
    lex = re.compile(r'\s*(\d+\.\d+|\d+|[a-zA-Z_]\w*|"qelib1.inc"|[;,{}\[\]])')
    src = src.strip()
    words = []
    pos = 0
    while pos < len(src):
        match = lex.match(src, pos)
        need(match is not None, "QASM character at " + str(pos))
        words.append(match[1])
        pos = match.end()
    it = iter(words)

    def take(expect=None):
        word = next(it, None)
        need(
            word is not None and (expect is None or expect == word), "QASM expected " + str(expect)
        )
        return word

    for word in ("OPENQASM", "2.0", ";", "include", '"qelib1.inc"', ";"):
        take(word)
    library = {}

    def call(op, names=None):
        size = ARITY.get(op)
        if size is None:
            need(op in library, "unknown macro")
            size = library[op][0]
        operands = []
        for i in range(size):
            if i:
                take(",")
            if names is None:
                take("q")
                take("[")
                operands.append(int(take()))
                take("]")
            else:
                operands.append(names.index(take()))
        take(";")
        need(len(set(operands)) == size, "overlapping arguments")
        if op in ARITY:
            return [(op, *operands)]
        return [(g, *(operands[i] for i in loc)) for g, *loc in library[op][1]]

    kind = take()
    while kind == "gate":
        op = take()
        names = [take()]
        token = take()
        while token == ",":
            names.append(take())
            token = take()
        need(
            token == "{"
            and len(set(names)) == len(names)
            and op not in ARITY
            and op not in library,
            "macro",
        )
        body = []
        token = take()
        while token != "}":
            body.extend(call(token, names))
            token = take()
        valid(len(names), body, True)
        library[op] = len(names), body
        kind = take()
    if macros is not None:
        macros.update(library)
    need(kind == "qreg", "qreg")
    take("q")
    take("[")
    n = int(take())
    take("]")
    take(";")
    flat = []
    for op in it:
        flat.extend(call(op))
    valid(n, flat, True)
    return n, flat


def cost(n, ops, width):
    valid(n, ops, True)
    finish = [0] * n
    count = cx = 0
    for op, *q in ops:
        tick = int(op in ("t", "tdg"))
        level = max(finish[j] for j in q) + tick
        for j in q:
            finish[j] = level
        count += tick
        cx += op == "cx"
    return [count, max(finish), cx, n - width]


# Bit-vector truth tables for small circuits, square-free ANFs for field layers,
# reduced decision diagrams for the remaining large carry circuits.
class BoolRing:
    def __init__(self, n, field=False):
        self.n = n
        if field:
            self.zero, self.one = frozenset(), frozenset([0])
            self.vars = [frozenset([1 << i]) for i in range(n)]
            self.add = lambda a, b: a ^ b

            def product(a, b):
                terms = set()
                for u in a:
                    for v in b:
                        terms.symmetric_difference_update((u | v,))
                return frozenset(terms)

            self.mul = product
        elif n <= 17:
            self.zero, self.one = 0, (1 << (1 << n)) - 1
            self.vars = [self.one // ((1 << (1 << j)) + 1) << (1 << j) for j in range(n)]
            self.add = lambda a, b: a ^ b
            self.mul = lambda a, b: a & b
        else:
            self.zero, self.one = 0, 1
            self.nodes = [(n, 0, 0), (n, 1, 1)]
            self.unique, self.memo = {}, {}
            self.vars = [self.node(i, 0, 1) for i in range(n)]

    def node(self, i, lo, hi):
        if lo == hi:
            return lo
        key = i, lo, hi
        if key not in self.unique:
            self.unique[key] = len(self.nodes)
            self.nodes.append(key)
        return self.unique[key]

    def apply(self, prod, a, b):
        if b < a:
            a, b = b, a
        if a == 0:
            return 0 if prod else b
        if a == b:
            return a if prod else 0
        if a == 1 and prod:
            return b
        key = prod, a, b
        if key in self.memo:
            return self.memo[key]
        i, l, r = self.nodes[a]
        j, s, t = self.nodes[b]
        if i < j:
            s = t = b
        if j < i:
            l = r = a
        val = self.node(min(i, j), self.apply(prod, l, s), self.apply(prod, r, t))
        self.memo[key] = val
        return val

    def add(self, a, b):
        return self.apply(False, a, b)

    def mul(self, a, b):
        return self.apply(True, a, b)


def classical(ring, ops, initial=()):
    # U_ref H_initial. A pending H on one CCZ leg conjugates it to CCX.
    state = ring.vars.copy()
    fourier = set(initial)
    for op, *q in ops:
        if op == "h":
            fourier.symmetric_difference_update(q)
            continue
        active = fourier.intersection(q)
        if op in ("cz", "ccz", "z"):
            need(len(active) == 1, "nonclassical diagonal reference")
            (target,) = active
            q.remove(target)
        else:
            need(not active and op in ("x", "cx", "ccx"), "invalid frame")
            target = q.pop()
        control = ring.one
        for wire in q:
            control = ring.mul(control, state[wire])
        state[target] = ring.add(state[target], control)
    need(not fourier, "open reference H")
    return state


def atoms(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask -= bit


def paths(n, ops):
    # One variable per H output. Phase terms keyed by square-free support.
    offset = 1 << (n + sum(g[0] == "h" for g in ops))
    rows = [1 << j for j in range(n)]
    angles = defaultdict(int)
    events, rotations, links = [], [], []
    pending = {}

    def phase(mask, c):
        if mask & offset:
            angles[0] += c
            c = -c
        idx = list(atoms(mask & (offset - 1)))
        for d in (1, 2, 3):
            for terms in itertools.combinations(idx, d):
                angles[sum(terms)] += c
            c *= -2

    def sign(factors):
        acc = {0}
        for row in factors:
            nxt = set()
            for b in atoms(row):
                for m in acc:
                    nxt.symmetric_difference_update((m | (b % offset),))
            acc = nxt
        for m in acc:
            angles[m] += 4

    for pos, (op, *q) in enumerate(ops):
        j = q[-1]
        if op == "h":
            v = n + len(events)
            sign([rows[j], 1 << v])
            events.append([pos, j, rows[j], v])
            rows[j] = 1 << v
            if j in pending:
                links.append((pending.pop(j), v))
            else:
                pending[j] = v
        elif op == "x":
            rows[j] ^= offset
        elif op == "cx":
            rows[j] ^= rows[q[0]]
        elif op in ANGLES:
            phase(rows[j], ANGLES[op])
            rotations.append([pos, rows[j], ANGLES[op]])
        elif op in ("cz", "ccz"):
            sign([rows[k] for k in q])
        else:
            raise RuntimeError("path gate " + op)
    need(not pending, "unmatched candidate H")
    return (offset, rows, events, rotations, links, {m: x % 8 for m, x in angles.items() if x % 8})


def evaluate(ring, trace):
    offset, rows, _, _, links, coeff = trace
    vals = {1 << j: a for j, a in enumerate(ring.vars)}
    vals[offset] = ring.one
    select = sum(1 << x for x, y in links)
    need(all(not (row & select) for row in rows), "live path in output")

    def monomial(m):
        result = ring.one
        for b in atoms(m):
            need(b in vals, "cyclic or nonlinear path dependency")
            result = ring.mul(result, vals[b])
        return result

    # Eliminate in closing order. The selector coefficient must be
    # 4*(closing variable XOR a Boolean polynomial in earlier variables).
    residual = dict(coeff)
    for x, y in links:
        bit = 1 << x
        need(residual.pop(bit | (1 << y), None) == 4, "broken H link")
        output = ring.zero
        for m in list(residual):
            if m & bit:
                need(residual.pop(m) == 4, "non-Boolean H difference")
                output = ring.add(output, monomial(m ^ bit))
        vals[1 << y] = output
    # Carry out exact Z/8 addition on three independent Boolean planes.
    planes = [ring.zero] * 3
    for m, c in residual.items():
        term = monomial(m)
        for j in range(3):
            if (c >> j) & 1:
                carry = term
                for k in range(j, 3):
                    old = planes[k]
                    planes[k] = ring.add(old, carry)
                    carry = ring.mul(old, carry)
    need(all(p == ring.zero for p in planes), "nonzero residual phase")
    answer = []
    for row in rows:
        out = ring.zero
        for b in atoms(row):
            out = ring.add(out, vals[b])
        answer.append(out)
    return answer


def dense(n, ops, common_h):
    # Literal dense array, column-major. Each entry is a 4-tuple of integers
    # in the power basis of w (w^4=-1), with common denominator sqrt(2)^common_h.
    # Skip zero amplitudes during propagation only.
    dim = 1 << n
    mat = [(0, 0, 0, 0)] * (dim * dim)
    norm = common_h - sum(g[0] == "h" for g in ops)
    need(norm >= 0, "denominator")
    for x in range(dim):
        vec = {(x, 0): 1}
        for op, *q in ops:
            bit = 1 << q[-1]
            out = defaultdict(int)
            for (b, k), value in vec.items():
                if op == "h":
                    out[b & ~bit, k] += value
                    out[b | bit, k] += -value if b & bit else value
                elif op in ("x", "cx", "ccx"):
                    flip = all((b >> i) & 1 for i in q[:-1])
                    out[b ^ (bit if flip else 0), k] += value
                else:
                    d = ANGLES.get(op, 4) if all((b >> i) & 1 for i in q) else 0
                    u = (k + d) % 8
                    out[b, u & 3] += value if u < 4 else -value
            vec = {a: v for a, v in out.items() if v}
        column = defaultdict(lambda: [0] * 4)
        for (b, k), value in vec.items():
            # sqrt(2)=w-w^3
            for d, s in [(1, 1), (3, -1)] if norm & 1 else [(0, 1)]:
                column[b][(k + d) & 3] += (value << (norm // 2)) * s * (-1 if k + d >= 4 else 1)
        for b, entry in column.items():
            mat[x * dim + b] = tuple(entry)
    return mat


def verify(name, ref, n, ops, full=True):
    wires, source = ref
    need(len(wires) == n, "width changed")
    resources = cost(n, ops, len(wires))
    entry = [19] if name == COM else []
    need(ops[: len(entry)] == [("h", i) for i in entry], "missing comparator basis change")
    ring = BoolRing(n, name.startswith("gf2^"))
    want = classical(ring, source, entry)
    trace = paths(n, ops[len(entry) :])
    got = evaluate(ring, trace)
    need(got == want, "output function mismatch")
    if full and n <= 10:
        h = max(sum(g[0] == "h" for g in gates) for gates in (source, ops))
        need(dense(n, source, h) == dense(n, ops, h), "dense unitary mismatch")
    return resources, trace


def sources():
    pins = json.loads(
        pinned("refs/pins.json", "323953c13026303ceb18e6140793d64b978aae7660670dab07dad7d76f205f8c")
    )
    return {name: read_qc(pinned("refs/" + name + ".qc", sha)) for name, (_, sha) in pins.items()}


def prior():
    return {
        path: pinned(path, sha)
        for sha, path in (
            line.split()
            for line in pinned(
                "audit/input.sha256",
                "15874545c6136658eff4808bc3f495a73539022a699cb34a763d8e9bf39b9d0a",
            ).splitlines()
        )
    }


def spans(n, step):
    return [[j, min(j + step, n)] for j in range(0, n, step)]


def reductions(trace):
    pending = dict(trace[-1])
    elim = []
    for x, y in trace[4]:
        need(pending.pop((1 << x) | (1 << y)) == 4, "link certificate")
        rest = [m for m in pending if m >> x & 1]
        need(all(pending.pop(m) == 4 for m in rest), "bad selector coefficient")
        elim.append([x, y, sorted(m ^ (1 << x) for m in rest)])
    return elim, sorted([m, c] for m, c in pending.items())


def carry_specs(refs):
    # Independent recurrence and mechanical test on unrestricted symbolic bits.
    specs = {}
    for nm in (ADD, COM):
        wires, raw = refs[nm]
        r = BoolRing(len(wires))
        entry = [19] if nm == COM else []
        want = classical(r, raw, entry)
        a = [0, 3, 6, 10, 13, 17, 21] if nm == COM else [0, 3, 6, 10, 13, 17, 21, 25, 28, 32]
        z = [2, 5, 9, 12, 16, 20, 23] if nm == COM else [2, 5, 9, 12, 16, 20, 24, 27, 31, 34]
        corrections = {3: [[1, 8]], 5: [[3, 15]]}
        if nm == COM:
            corrections[6] = [[3, 19]]
        else:
            corrections.update({7: [[5, 23], [3, 19]], 9: [[7, 30]]})
        answer = r.vars.copy()
        carry, sums, steps = [], [], []
        for i, (ia, iz) in enumerate(zip(a, z)):
            u = r.add(r.vars[ia], r.one if nm == COM else r.zero)
            v = r.vars[ia + 1]
            sums.append(r.add(u, v))
            old = r.zero if i == 0 else carry[-1]
            f = r.add(u, r.mul(r.add(old, u), sums[-1]))
            for prev, j in corrections.get(i, []):
                f = r.add(f, r.mul(carry[prev], r.vars[j]))
            carry.append(r.add(r.vars[iz], f))
            steps.append([ia, ia + 1, iz, corrections.get(i, [])])
        if nm == COM:
            answer[z[-1]] = r.add(carry[-1], r.one)
            targets = []
        else:
            for i, v in zip(z, carry):
                answer[i] = v
            targets = [35] + z[:8] + [30]
            for j, v in zip(targets, sums):
                answer[j] = r.add(answer[j], v)
        need(answer == want, "carry specification " + nm)
        specs[nm] = dict(
            entry=entry,
            invertA=int(nm == COM),
            stages=steps,
            sumTargets=targets,
            keep=[len(z) - 1] if nm == COM else list(range(len(z))),
            finalX=[23] if nm == COM else [],
        )
    # Truth tables in little-endian variable order.
    identities = []
    for names in ["a b r", "u v r s t", "u c d p q w"]:
        dim = len(names.split())
        values = []
        for mask in range(1 << dim):
            b = [mask >> j & 1 for j in range(dim)]
            if dim == 3:
                a, v, r = b
                left = (a & v) ^ ((a ^ v) & r)
                right = a ^ ((a ^ r) & (a ^ v))
            elif names.startswith("u v r"):
                u, v, r, s, t = b
                left = (u & t) ^ (r & (v ^ (s & t)))
                right = ((u ^ (s & r)) & t) ^ (r & v)
            else:
                u, c, d, p, q, w = b
                left = (u & (q ^ w)) ^ (c & (d ^ (p & (q ^ w))))
                right = ((u ^ (c & p)) & (q ^ w)) ^ (c & d)
            need(left == right, "identity truth table")
            values.append(left)
        identities.append([names, sum(v << j for j, v in enumerate(values))])
    return specs, identities


def checkpoint(name, file, n, ops, trace, metrics):
    off, rows, events, rotations, pairs, coeff = trace
    entry = int(name == COM)
    elim, remain = reductions(trace)
    # Encode the rows of the odd phase matrix as a second, transposed packing.
    odd = [m for _, m, c in rotations if c % 2]
    transpose = [
        sum(((m >> i) & 1) << k for k, m in enumerate(odd)) for i in range(off.bit_length() - 1)
    ]
    return dict(
        file=file,
        sha256=digest((ROOT / file).read_bytes()),
        name=name,
        n=n,
        costs=metrics,
        entryLength=entry,
        ops=ops,
        offset=off,
        wireRows=rows,
        hadamards=events,
        rotations=rotations,
        oddRows=transpose,
        poly=sorted([m, c] for m, c in coeff.items()),
        eliminate=elim,
        residual=remain,
        chunks=dict(
            ops=spans(len(ops) - entry, 8),
            rotations=spans(len(rotations), 4),
            paths=spans(len(pairs), 1),
            residual=spans(len(remain), 4),
            outputs=spans(n, 1),
        ),
    )


def compare_masks(n, ops, rotations):
    need(paths(n, ops)[3] == rotations, "parity witness mismatch")


def mutations(refs, baseline, records):
    logs = []

    def reject(label, action, *args):
        try:
            action(*args)
        except RuntimeError as err:
            logs.append([label, str(err)])
            return
        raise RuntimeError("accepted corruption " + label)

    for nm, desc, old, new in [
        (ADD, "wrong-last-adder-target", "q[33],q[30]", "q[33],q[31]"),
        (COM, "deleted-input-H", "h q[19];", ""),
        (COM, "forward-for-inverse", "back q[", "rel q["),
        ("mod5_4", "wrong-Tdg", "tdg a;", "t a;"),
        ("mod5_4", "corrupt-CX-basis", "cx z,b;", "cx a,b;"),
    ]:
        src = baseline["u14/" + nm + ".qasm"]
        changed = src.replace(old, new, 1)
        need(src != changed, "bad control setup")
        n, g = qasm(changed)
        reject("U14/" + desc, verify, nm, refs[nm], n, g, False)
    for nm in sorted(refs):
        n, ops, trace = records[nm]

        # No file pins, cost checks, or expected circuit lengths in these semantic calls.
        def bad(label, new, nm=nm, n=n, ops=ops):
            need(new != ops, "no-op mutation")
            valid(n, new, True)
            reject(nm + "/" + label, verify, nm, refs[nm], n, new, False)

        ix = next(i for i, g in enumerate(ops) if g[0] == "cx")
        _, a, b = ops[ix]
        bad("swap-CX-legs", ops[:ix] + [("cx", b, a)] + ops[ix + 1 :])
        sign = next(i for i, g in enumerate(ops) if g[0] in ("t", "tdg"))
        k, j = ops[sign]
        bad("T-sign", ops[:sign] + [("tdg" if k == "t" else "t", j)] + ops[sign + 1 :])
        bad("drop-parity", ops[:sign] + ops[sign + 1 :])
        # Redirect an actual carry/accumulator target by one position, preserving arity.
        pos = next(
            i
            for i in reversed(range(len(ops)))
            if ops[i][0] == "cx" and ops[i][2] + 1 < n and ops[i][1] != ops[i][2] + 1
        )
        _, a, b = ops[pos]
        bad("target-plus-one", ops[:pos] + [("cx", a, b + 1)] + ops[pos + 1 :])
        rows = [row.copy() for row in trace[3]]
        rows[0][1] ^= 1
        reject(nm + "/mask-bit", compare_masks, n, ops[int(nm == COM) :], rows)
    for nm in (ADD, COM):
        n, ops, _ = records[nm]
        i = next(i for i, g in enumerate(ops) if g == ("cx", 2, 3))
        changed = ops[:i] + [("cx", 1, 3)] + ops[i + 1 :]
        reject(nm + "/wrong-carry-source", verify, nm, refs[nm], n, changed, False)
    need(len(logs) >= 25 and len({a for a, b in logs}) == len(logs), "mutation coverage")
    return logs


def crosschecks():
    # Exercise every native gate, including cases outside the submitted alphabet.
    lhs = [("ccx", 0, 1, 2), ("cz", 0, 2), ("s", 2), ("sdg", 1), ("z", 0), ("x", 1), ("h", 2)]
    rhs = [
        ("h", 2),
        ("ccz", 0, 1, 2),
        ("h", 2),
        ("h", 2),
        ("cx", 0, 2),
        ("h", 2),
        ("t", 2),
        ("t", 2),
        ("tdg", 1),
        ("tdg", 1),
        ("s", 0),
        ("s", 0),
        ("x", 1),
        ("h", 2),
    ]
    need(dense(3, lhs, 5) == dense(3, rhs, 5), "native gate identities")
    need(
        classical(BoolRing(3), lhs[:1]) == evaluate(BoolRing(3), paths(3, rhs[:3])), "CCX semantics"
    )
    # Check the affine constant, including global phase, with an exact matrix.
    identity = [("x", 0), ("x", 0)]
    minus = [("x", 0), ("z", 0), ("x", 0), ("z", 0)]
    need(
        dense(1, minus, 0) != dense(1, identity, 0) and paths(1, minus)[-1] == {0: 4}, "global sign"
    )


def local_blocks(prior_files):
    # Independent dense computation of every distinct local nonlinear U14 macro.
    library = {}
    for file in prior_files:
        if file.startswith("u14/"):
            other = {}
            qasm(prior_files[file], other)
            need(not library or library == other, "different U14 library")
            library = other
    blocks = {}
    for key in ("fan", "duo", "tri", "rel", "back", "pair", "undo"):
        n, g = library[key]
        z = 1 << (n - 1)
        need(g[0] == g[-1] == ("h", n - 1), "macro envelope")
        tr = paths(n, g[1:-1])
        need(tr[1] == [1 << j for j in range(n)], "macro linear map")
        residual = {
            "rel": {3: 6},
            "back": {3: 2},
            "pair": {3: 6, 12: 6, 13: 4},
            "undo": {3: 2, 12: 2, 13: 4},
        }.get(key, {})
        polynomial = {**residual, **{z | (3 << i): 4 for i in range(0, n - 1, 2)}}
        need(tr[-1] == polynomial, "macro phase " + key)
        matrix = dense(n, g, 2)
        for x in range(2 * z):
            bit = sum((x >> i & 3) == 3 for i in range(0, n - 1, 2)) & 1
            angle = sum(c for m, c in residual.items() if x & m == m) % 8
            target = [0] * 4
            target[angle % 4] = 2 if angle < 4 else -2
            for y in range(2 * z):
                expected = tuple(target) if y == x ^ (bit * z) else (0, 0, 0, 0)
                need(matrix[2 * z * x + y] == expected, "local dense " + key)
        blocks[key] = dict(
            n=n, ops=g, rotations=tr[3], poly=sorted([m, v] for m, v in polynomial.items())
        )
    print("U14 local phases and dense matrices OK", *blocks)
    return blocks


def cut_proof(item, bundle):
    # Fresh carry coordinates replace dirty input carry wires bijectively.
    # Small formal ANFs, kept separate from the full unrestricted BDD check.
    nm, n = item["name"], item["n"]
    spec = bundle["carry"].get(nm)
    inputs = [{1 << j} for j in range(n)]
    desired = [p.copy() for p in inputs]
    one = {0}
    peak = 0

    def times(a, b):
        nonlocal peak
        result = set()
        for u in a:
            for v in b:
                result.symmetric_difference_update((u | v,))
        peak = max(peak, len(a), len(b), len(result))
        return result

    if spec:
        carry = []
        summands = []
        for a, b, z, aux in spec["stages"]:
            u = inputs[a] ^ (one if spec["invertA"] else set())
            s = u ^ inputs[b]
            summands.append(s)
            correction = u ^ times(u ^ (carry[-1] if carry else set()), s)
            for j, w in aux:
                correction ^= times(carry[j], inputs[w])
            carry.append({1 << z})
            inputs[z] = carry[-1] ^ correction
        desired = [p.copy() for p in inputs]
        for idx in spec["keep"]:
            desired[spec["stages"][idx][2]] = carry[idx]
        for j, s in zip(spec["sumTargets"], summands):
            desired[j] ^= s
        for j in spec["finalX"]:
            desired[j] ^= one
    ref = [p.copy() for p in inputs]
    frames = set(spec["entry"]) if spec else set()
    for k, *w in bundle["references"][nm]["ops"]:
        if k == "h":
            frames.symmetric_difference_update(w)
        elif k == "ccz":
            (t,) = frames.intersection(w)
            w.remove(t)
            ref[t] ^= times(ref[w[0]], ref[w[1]])
        else:
            need(k in ("cx", "x") and not frames.intersection(w), "cut reference")
            ref[w[-1]] ^= one if k == "x" else ref[w[0]]
        peak = max(peak, max(map(len, ref)))
    need(not frames and (not spec or ref == desired), "cut recurrence")
    values = {1 << j: v for j, v in enumerate(inputs)}
    values[item["offset"]] = one

    def anf(terms):
        nonlocal peak
        acc = set()
        for m in terms:
            a = one
            for u in atoms(m):
                a = times(a, values[u])
            acc ^= a
            peak = max(peak, len(acc))
        return acc

    for x, y, terms in item["eliminate"]:
        values[1 << y] = anf(terms)
    need(all(v == 4 for m, v in item["residual"]), "expected sign only")
    need(not anf(m for m, v in item["residual"]), "cut residual")
    need([anf(atoms(row)) for row in item["wireRows"]] == ref, "cut outputs")
    item["inputANF"] = [sorted(v) for v in inputs]
    item["closeANF"] = [sorted(values[1 << y]) for x, y, _ in item["eliminate"]]
    item["outputANF"] = [sorted(v) for v in ref]
    print("CUT", item["file"], "max observed ANF size", peak)


def packed_check(c):
    # Independent interpolation of a path phase. A degree <=3 multilinear
    # polynomial over Z/8 is determined by inputs of Hamming weight <=3.
    off = c["offset"]
    size = off.bit_length() - 1
    expected = dict(c["poly"])
    need(
        len(expected) == len(c["poly"])
        and all(0 <= m < off and m.bit_count() <= 3 and 1 <= v <= 7 for m, v in expected.items()),
        "phase support",
    )
    h, rot = c["hadamards"], c["rotations"]
    npts = 0
    for d in range(4):
        for indices in itertools.combinations(range(size), d):
            sample = sum(1 << i for i in indices)
            active = sample | off
            left = sum(angle for _, row, angle in rot if (row & active).bit_count() & 1)
            left += 4 * sum((active & row).bit_count() for _, _, row, v in h if sample >> v & 1)
            sub = sample
            while True:
                left -= expected.get(sub, 0)
                if not sub:
                    break
                sub = (sub - 1) & sample
            need(left % 8 == 0, "interpolation")
            npts += 1
    # Check contiguous slices and both orientations of the odd masks.
    for bit, row in enumerate(c["oddRows"]):
        for pos, mask in enumerate(m for _, m, a in rot if a % 2):
            need((row >> pos & 1) == (mask >> bit & 1), "transpose")
    for kind, key in [
        ("ops", "ops"),
        ("rotations", "rotations"),
        ("paths", "eliminate"),
        ("residual", "residual"),
        ("outputs", "wireRows"),
    ]:
        end = 0
        for a, b in c["chunks"][kind]:
            need(a == end and b > a, "gap in certificate")
            end = b
        need(
            end == len(c[key]) - (c["entryLength"] if kind == "ops" else 0), "truncated chunk range"
        )
    c["chunks"]["coefficients"] = [npts, 16]
    print("INTERPOLATE", c["file"], npts)


def serialize(obj):
    return (json.dumps(obj, sort_keys=True, separators=(",", ":")) + "\n").encode("ascii")


def all_trials(refs, kept):
    # Replay every distinct complete circuit passed to the final Pareto filter,
    # including dominated or cost-tied networks. Archive pins are for provenance.
    data = gzip.decompress((ROOT / "audit/search.json.gz").read_bytes())
    need(
        digest(data) == "4a039e0b9c68e00a0dfa198479a8ec63faa2c8ab0a65d5c2964444f304c71f5b",
        "search SHA",
    )
    trials = json.loads(data)
    need(trials.keys() == refs.keys(), "search coverage")
    total = 0
    for name, rows in trials.items():
        enrolled = {}
        for n, expected, gates in rows:
            ops = tuple(tuple(g) for g in gates)
            need(ops not in enrolled, "trial duplicate")
            if ops in kept[name]:
                result = kept[name][ops]
                need(n == len(refs[name][0]), "trial width")
            else:
                result, _ = verify(name, refs[name], n, list(ops))
            need(result == expected + [0], "trial costs")
            enrolled[ops] = result
        need(enrolled.keys() >= kept[name].keys(), "unregistered gate list")
        for v in kept[name].values():
            need(
                not any(w != v and all(a <= b for a, b in zip(w, v)) for w in enrolled.values()),
                "search dominance",
            )
        for costs in enrolled.values():
            need(
                any(all(i <= j for i, j in zip(k, costs)) for k in kept[name].values()),
                "unpublished nondominated schedule " + name,
            )
        print("SEARCH", name, len(rows), "distinct schedules OK")
        total += len(rows)
    print("SEARCH TOTAL", total, "SHA256", digest(data))


def main(emit):
    crosschecks()
    refs = sources()
    prior_files = prior()
    files = dict(prior_files)
    files.update(
        {
            str(f.relative_to(ROOT)): f.read_text("ascii")
            for f in sorted((ROOT / "circuits").glob("*.qasm"))
        }
    )
    headline = [
        "u14/" + ADD + ".qasm",
        "u14/" + COM + ".qasm",
        "circuits/" + ADD + ".qasm",
        "circuits/" + COM + ".qasm",
        "circuits/gf2^4_mult.qasm",
    ]
    expect = [
        [90, 25, 238, 0],
        [67, 27, 203, 0],
        [79, 20, 208, 0],
        [67, 16, 120, 0],
        [39, 4, 138, 0],
    ]
    local = local_blocks(prior_files)
    selected = {}
    records = {}
    manifest = {}
    kept = defaultdict(dict)
    groups = defaultdict(list)
    for file, src in files.items():
        nm = Path(file).stem.split("__")[0]
        need(nm in refs, "unknown file " + file)
        n, ops = qasm(src)
        metrics, tr = verify(nm, refs[nm], n, ops)
        mode = "ANF" if nm.startswith("gf2^") else ("ROBDD" if n > 17 else "TABLE")
        if n <= 10:
            mode += "+DENSE" + str(1 << n)
        sha = digest(src.encode("ascii"))
        manifest[file] = dict(n=n, costs=metrics, mode=mode, sha256=sha, measurements=0)
        print("OK", file, n, *metrics, mode, sha)
        if file.startswith("circuits/"):
            groups[nm].append(metrics)
            kept[nm][tuple(ops)] = metrics
            if "__" not in file:
                records[nm] = n, ops, tr
        if file in headline:
            need(metrics == expect[headline.index(file)], "headline cost")
            selected[file] = checkpoint(nm, file, n, ops, tr, metrics)
    need(set(records) == set(refs) and set(selected) == set(headline), "missing benchmark")
    for nm, group in groups.items():
        need(len({tuple(v) for v in group}) == len(group), "duplicate metric vector")
        for a, b in itertools.permutations(group, 2):
            need(any(i > j for i, j in zip(a, b)), "dominated vector " + nm)
    all_trials(refs, kept)
    header = "benchmark file qubits T Tdepth CNOT extra measurements verification sha256".split()
    lines = ["\t".join(header)]
    for name in refs:
        paths_for_name = [
            path for path in manifest
            if path.startswith("circuits/") and Path(path).stem.split("__")[0] == name
        ]
        for path in sorted(paths_for_name, key=lambda p: manifest[p]["costs"]):
            r = manifest[path]
            row = (name, path, r["n"], *r["costs"], r["measurements"], r["mode"], r["sha256"])
            lines.append("\t".join(map(str, row)))
    table = ("\n".join(lines) + "\n").encode("ascii")
    if emit:
        (ROOT / "pareto.tsv").write_bytes(table)
    need((ROOT / "pareto.tsv").read_bytes() == table, "Pareto table mismatch")
    print("SHA256 pareto.tsv", digest(table))
    specs, tables = carry_specs(refs)
    source_names = sorted({o["name"] for o in selected.values()})
    bundle = dict(
        schema=1,
        resources=["T", "Tdepth", "CX", "extra"],
        measurements=0,
        carry=specs,
        identities=tables,
        u14Blocks=local,
        references={
            k: dict(
                wires=refs[k][0],
                ops=refs[k][1],
                chunks=spans(len(refs[k][1]), 8),
                pin=json.loads((ROOT / "refs/pins.json").read_text())[k],
            )
            for k in source_names
        },
        candidates=[selected[k] for k in headline],
    )
    for item in bundle["candidates"]:
        cut_proof(item, bundle)
        packed_check(item)
    ledger = mutations(refs, prior_files, records)
    for key, reason in ledger:
        print("REJECT", key, reason)
    for file, obj in [
        ("lean_handoff_bundle.json", bundle),
        ("metrics.json", manifest),
        ("mutations.json", ledger),
    ]:
        data = serialize(obj)
        if emit:
            (ROOT / file).write_bytes(data)
        need((ROOT / file).read_bytes() == data, "artifact disagrees " + file)
        print("SHA256", file, digest(data))
    print(
        "PASS",
        len(refs),
        "benchmarks",
        len(files) - len(prior_files),
        "candidates",
        len(prior_files),
        "replays",
        str(len(ledger)) + "/" + str(len(ledger)),
        "rejected",
    )


if __name__ == "__main__":
    import sys

    need(sys.argv[1:] in ([], ["--emit"]), "usage: verify_quantum_tcount.py [--emit]")
    try:
        main(bool(sys.argv[1:]))
    except (KeyError, ValueError, IndexError, StopIteration, OSError, TypeError) as ex:
        raise RuntimeError("input mismatch " + str(ex)) from ex
