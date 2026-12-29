"""Original-wire Boolean synthesis and exact diagonal repairs for Hamming high.

One/two/three character words denote X, CX and CCX. The last letter is
the target. In the prefix every payload has a common control o, so
controls of those payloads can be derived under the restriction o=1.
The temporary products themselves must be uncomputed on both branches.
"""

from collections import Counter, defaultdict
from itertools import combinations_with_replacement
from pathlib import Path

BASE = Path(__file__).resolve().parent
source = (BASE.parent / "reference/qc/ham15-high.qc").read_text().splitlines()
wires = next(s.split()[1:] for s in source if s.startswith(".v "))
ops = []


def emit(*words):
    for word in words:
        ops.extend((p, 0) for p in word.split())


def apply(w, src, target, s="o", cancel_dirty=False):
    # perform  src*T control, optionally cancel dirty src initially
    fan = [(target[0] + t, 0) for t in target[1:]]
    if cancel_dirty:
        emit(src + s + target[0])
    q = w.split()
    ops.extend(fan)
    ops.extend((p, 1) for p in q)
    emit(src + s + target[0])
    ops.extend((p, -1) for p in q[::-1])
    ops.extend(fan[::-1])


# 0-7
apply("3l2 43 j3 fj4 k 4k3 k 3l2 jf f cf2 f jf j2 2m1 1n0", "0", "b")
# 7-9
apply("1n0 kl2 2m1 fl1 1n0", "0", "c", cancel_dirty=True)
# 9-25
apply(
    "f j fj3 j f 3k2 jf f cf2 f jf 2l0 1l m lm0 m 1l 0n4", "4", "b", cancel_dirty=True
)
apply("l lm1 l 1n0", "0", "h", cancel_dirty=True)
apply("1n0 mf f fl1 f mf 1n0", "0", "d")
apply("ln0", "0", "m")
# 25-32
apply("lm1 1n0", "0", "j")
apply("mn0", "0", "k")
apply("ln0 1m0 f fk2 f 2l1 1m0", "0", "c")
apply("lm0", "0", "nd")
# 32-37
apply("2l1 jf cf2 jf j2 2l1 j1 1m0", "0", "b", cancel_dirty=True)
apply("fl1 1m0", "0", "k")
# 37-50
apply("lm1 1n0", "0", "fa")
apply("fl1 1n0", "0", "c")
apply("1m0 c2 c fc2 c 2j1 1m0 cn0", "0", "b")
apply("fm0", "0", "nj")
apply("mn0", "0", "l")
apply("1m0 fl1 1m0", "0", "b", cancel_dirty=True)
apply("ln0", "0", "k")
apply("lm0", "0", "c")
# 50-56
emit("nom mon")
apply("cm0", "0", "b")
emit("moc")
apply("mn0", "0", "j")
apply("cj2 2m1 1n0", "0", "b")
# 56-71
emit("lok lm mol lm")
# l += o*(1+m+u*m*k')
emit("ol mol")
apply("10 204 mk2 204 10", "4", "l", cancel_dirty=True)
# c += o*(1+l'+m*(l'+u)*k')
emit("oc loc")
apply("10 l0 2m4 0k2 2m4 l0 10", "4", "c", cancel_dirty=True)
# d += o*(l'+ (1+f)*m*l'+U1*(m+f))
emit("lod")
apply("f 2f4 ml2 2f4 f fm 1m4 fm", "4", "d", cancel_dirty=True)
emit("fom om")
# 71+
tail = (
    "lmno nof lmnoe fmno om nof mno mnof fom on lno lnk lnm lmnj lmnog "
    "mon mol no ol lnoh lmo on lmnoi lo ol mn ko mnj nm kn nj jn jm mi "
    "im ml jl lh hl hk kg gk gj jf fj fi ie ei eh hd dh dg gc cg cf fb bf be ea ae ad"
)


def classic(w):
    if len(w) <= 3:
        emit(w)
        return
    k = len(w) - 4
    q = [w[:2] + str(k)]
    for i in range(k):
        q.append(str(k - i) + w[2 + i] + str(k - i - 1))
    apply(" ".join(q), "0", w[-1], w[-2])


for i, w in enumerate(tail.split(), 71):
    if i in [82, 83, 87]:
        continue
    if i == 81:
        emit("ok om lno om ok")
    elif i == 86:
        emit("nl mon nl")
    else:
        classic(w)


def update(x, g):
    if len(g) == 1:
        x[g[0]] ^= x["*"]
    if len(g) == 2:
        x[g[1]] ^= x[g[0]]
    if len(g) == 3:
        x[g[2]] ^= x[g[0]] & x[g[1]]


def reduce_sign(x, m, basis):
    while x and x.bit_length() in basis:
        y, k = basis[x.bit_length()]
        x ^= y
        m ^= k
    return x, m


def phase_repair():
    # Through the final CCX, no payload-only letter acts as a control
    # for a nonlinear gate. Every tested sign is affine in those seven bits.
    # The eight assignments of weight <=1 span the affine evaluation problem.
    controls = "cfjklmno01234"
    payload = "abdeghi"
    q = 1 << len(controls)
    num = q * (len(payload) + 1)
    x = {
        w: ((1 << num) - 1)
        // ((1 << (2 << i)) - 1)
        * (((1 << (1 << i)) - 1) << (1 << i))
        for i, w in enumerate(controls)
    }
    for i, w in enumerate(payload):
        x[w] = ((1 << q) - 1) << ((i + 1) * q)
    x["*"] = (1 << num) - 1
    free = {}
    errs = []
    phase = defaultdict(list)

    def step(i):
        for a, b in combinations_with_replacement(sorted(wires), 2):
            if a in payload and b in payload and a != b:
                continue
            free.setdefault(x[a] & x[b], (i, a, b))

    step(0)
    stop = 1 + max(i for i, (p, m) in enumerate(ops) if len(p) == 3)
    for i, (p, m) in enumerate(ops[:stop]):
        if p[-1] not in payload and any(a in payload for a in p[:-1]):
            raise ValueError("feedback from payload")
        if len(p) == 3 and not m:
            a, b, t = p
            errs.append((i, p, x[a] & x[b] & x[t], x[a], x[b]))
        update(x, p)
        if len(p) == 3:
            step(i + 1)
    columns = sorted(free, key=lambda z: free[z][1] != free[z][2])
    basis = {}
    for i, v in enumerate(columns):
        r, m = reduce_sign(v, 1 << i, basis)
        if r:
            basis[r.bit_length()] = r, m
    support = 0
    exact = set()
    terms = {}
    for i, p, z, u, v in errs:
        defect, m = reduce_sign(z, 0, basis)
        if not defect:
            support ^= m
            continue
        exact.add(i)
        a, b, _ = p
        for h, label, c in [(u, a, 1), (v, b, 1), (u ^ v, a + b, -1)]:
            j, t, k = terms.get(h, (i, label, 0))
            terms[h] = j, t, k + c
    for i, t, k in terms.values():
        if k % 8:
            phase[i].append((t, k % 8))
    for j, z in enumerate(columns):
        if (support >> j) & 1:
            i, a, b = free[z]
            if a == b:
                phase[i].append((a, 4))
            else:
                phase[i].extend([(a, 2), (b, 2), (a + b, -2)])
    print("Clifford sign rank", len(basis), "exact corrections", len(exact))
    return exact, phase


def generate():
    exact, phase = phase_repair()
    result = []

    def emit_gate(name, *q):
        result.append(" ".join((name, *q)))

    for i, (p, m) in enumerate(ops):
        for t, k in phase[i]:
            if len(t) == 2:
                emit_gate("CNOT", *t)
            for gate in ["", "T", "S", "S T", "Z", "Z T", "S*", "T*"][k % 8].split():
                emit_gate(gate, t[-1])
            if len(t) == 2:
                emit_gate("CNOT", *t)
        if len(p) < 3:
            emit_gate("CNOT" if len(p) == 2 else "X", *p)
            continue
        a, b, t = p
        repair = not m and i not in exact
        if repair:
            emit_gate("S*", t)
        emit_gate("H", t)
        for j, v in enumerate((a, b, a, b)):
            emit_gate("T*" if j % 2 == (m >= 0) else "T", t)
            emit_gate("CNOT", v, t)
        emit_gate("H", t)
        if repair:
            emit_gate("S", t)
    return result


if __name__ == "__main__":
    gates = generate()
    header = [".v " + " ".join(wires), ".i " + " ".join(wires), "BEGIN"]
    (BASE / "out").mkdir(exist_ok=True)
    (BASE / "out/ham15-high.qc").write_text("\n".join(header + gates + ["END", ""]))
    print("ham15-high", dict(Counter(g.split()[0] for g in gates)))
