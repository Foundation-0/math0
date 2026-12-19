"""Independent exact replay and algebraic saturation of the six-form relaxation.
Data transcribed from the erdos-311 study certificate and dual certificate.
No shared code with the prior verifiers. Polynomial coefficients ascend in q or t.
"""

from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product


def check(test, label):
    if not test:
        raise ValueError(label)


def poly(values):
    a = list(values)
    while a and not a[-1]:
        a.pop()
    return tuple(a)


def add(*args):
    a = [0] * max(map(len, args), default=0)
    for p in args:
        for i, x in enumerate(p):
            a[i] += x
    return poly(a)


def scale(p, c, shift=0):
    return poly((0,) * shift + tuple(c * x for x in p))


def sub(a, b):
    return add(a, scale(b, -1))


def mul(p, q):
    a = [0] * (len(p) + len(q))
    for i, x in enumerate(p):
        if x:
            for j, y in enumerate(q):
                a[i + j] += x * y
    return poly(a)


def rem(p, d):
    while len(p) >= len(d):
        p = sub(p, scale(d, Q(p[-1], d[-1]), len(p) - len(d)))
    return p


def deriv(p):
    return poly(i * p[i] for i in range(1, len(p)))


def ev(p, q):
    v = 0
    for a in reversed(p):
        v = v * q + a
    return v


LOW, HIGH = Q(43, 40), Q(1077, 1000)
W = (
    (4, 3, 6, 6, 6, 3),
    (0, 4, 3, 3, 7, 3),
    (0, 0, 4, -2, 4, 2),
    (0, 0, 2, 0, 2, 2),
    (0, 0, 2, -2, 2),
    (0, 0, 2, 0, 2, 2),
)
H = (0, 4, 7, 1, 11, 5)
G = (2, -2, 2, -2, -9, 3, -11, -5)
F = (0, 0, 0, -2, 0, -2, -2)
U = (-6, 6, -6, 6, 139, -45, 145, 91)
V = (0, 0, 0, 108, 12, 114, 114, 54, 18)
CROSS = sub(mul((4, 2), U), scale(V, 5))
PHASES = ((9, 14), (9, 15), (10, 15), (10, 16))
WORDS = (
    "20202020231231",
    "202020202312312",
    "202020202313231",
    "222222202312312",
    "220222202312312",
    "202020202231231",
    "220220220231231",
)


def lower(p, lo=LOW, hi=HIGH):
    # Interval Horner, positive argument.
    v = 0
    for a in reversed(p):
        v = a + v * (lo if v >= 0 else hi)
    return v


def digits(x, n=40):
    k = x * 10**n
    return f"{k // 10**n}.{int(k % 10**n):0{n}d}"


def forms(x, y, z):
    return x, x - y, x - z, x - y - z, x - y + z, x + y - z


def crossing():
    check(all(lower(p) > 0 for p in (*W, V)), "positivity")
    check(lower(sub(mul(deriv(U), V), mul(U, deriv(V)))) > 0, "C increasing")
    check(ev(CROSS, LOW) < 0 < ev(CROSS, HIGH), "crossing")
    left, h = LOW, HIGH
    for _ in range(180):
        m = (left + h) / 2
        if ev(CROSS, m) > 0:
            h = m
        else:
            left = m
    check(ev(CROSS, left) < 0 < ev(CROSS, h), "strict root bracket")
    a, b = 5 / (2 * h + 4), 5 / (2 * left + 4)
    check(digits(a) == digits(b) and digits(left) == digits(h), "decimal cells")
    check(
        Q("0.81272134509199891934")
        < a
        < b
        < Q("0.81272134509199891935")
        < Q("0.81272134509199892"),
        "rate",
    )
    euler = sub(scale(deriv(F), 1, 1), F)
    check(lower(scale(euler, -1)) > 0, "stationarity rejection")
    check(b < Q(int(a * 10**40) + 1, 10**40), "strict upper cell")
    print("strict upper at 40 places", digits(Q(int(a * 10**40) + 1, 10**40)))
    print("q and c (40 places truncated)", digits(left), digits(a))
    print("qF'-F", euler, "crossing coefficients", CROSS)
    return left, h


def det(rows):
    """Laplace expansion with a subset cache, over Z[q]."""

    @cache
    def expand(cols):
        if not cols:
            return (1,)
        row = rows[len(rows) - len(cols)]
        return add(
            *(
                scale(mul(row[j], expand(cols[:k] + cols[k + 1 :])), (-1) ** k)
                for k, j in enumerate(cols)
                if row[j]
            )
        )

    return expand(tuple(range(len(rows))))


def prior_dual(scores):
    q, c = Q("1.076085075281249685"), Q("0.8127213450919989")
    width = 1 - 1 / q
    a, b = (q**14 / 3 - 1 / q) / width, (q**9 / 2 - 1 / q) / width
    i, j, k, m = (
        Q(x, 10**21)
        for x in (
            11271420296107884895,
            287834507584034725068,
            114792792275615204585,
            53000371892085060623,
        )
    )
    weights = (a, b - a - i - j - k, i, j, k, m, 1 - b - m)
    check(sum(weights) == 1 and min(weights) > 0 and 2 * c * (q + 2) < 5, "old witness")
    for f, r in enumerate((q, 1, 1 / q, 1 / q, 1 / q, 1 / q)):
        saved = sum(
            w * q ** (-t)
            for w, path in zip(weights, scores)
            for t, v in enumerate(path)
            if v[f] == 0
        )
        check(1 - c * r - width * saved > Q(17, 10**18), "old slack")


def saturation(left, h):
    # Unknowns are absolute phase lengths per word. Target equalities
    # sum m_w sum_k q^(-k) [f=0] = 1 - B(q) r_f.
    cuts = ((6,), (0,) * 15 + (2,), (0,) * 10 + (3,), (0, 6))  # scaled by 6q
    check(all(lower(sub(b, a), left, h) > 0 for a, b in zip(cuts, cuts[1:])), "cuts")
    check(h**9 < 2 < left**10 and h**14 < 3 < left**15, "phase ranges")
    groups = (0, 1, 1, 1, 1, 2, 2)
    rows = [
        [(0, 6) if g == i else () for g in groups] + [sub(cuts[i + 1], cuts[i])] for i in range(3)
    ]
    scores = []
    for word, g in zip(WORDS, groups):
        b, j = PHASES[g]
        w = (0, 0) + tuple(map(int, word))
        check(
            len(word) == j
            and all(x in ((0, 2) if k < b else range(4)) for k, x in enumerate(w[2:])),
            "legal word",
        )
        scores.append([forms(w[k + 2], w[k + 1], w[k]) for k in range(j)])
    prior_dual(scores)
    for f, power in enumerate((1, 0, -1, -1, -1, -1)):
        row = []
        for path in scores:
            hit = add(*((0,) * (14 - k) + (1,) for k, v in enumerate(path) if v[f] == 0))
            row.append(mul((4, 2), hit))
        row.append(sub((0,) * 14 + (4, 2), (0,) * (14 + power) + (5,)))
        rows.append(row)
    for idx in combinations(range(3, 9), 4):
        square = [rows[i] for i in (0, 1, 2) + idx]
        d = det([r[:-1] for r in square])
        if lower(d, left, h) > 0 or lower(scale(d, -1), left, h) > 0:
            break
    else:
        raise ValueError("singular support")
    nums = [det([r[:j] + [r[-1]] + r[j + 1 : -1] for r in square]) for j in range(7)]
    if lower(d, left, h) <= 0:
        nums, d = [scale(n, -1) for n in nums], scale(d, -1)
    check(all(lower(n, left, h) > 0 for n in nums), "positive algebraic masses")

    def residual(row, masses):
        return rem(sub(add(*(mul(a, n) for a, n in zip(row, masses))), mul(row[-1], d)), CROSS)

    for i, row in enumerate(rows):
        check(not residual(row, nums), ("residual", i))
    for axis, den, power in ((0, 2, 10), (1, 3, 15)):
        moment = add(*(scale(n, den, power - PHASES[g][axis]) for g, n in zip(groups, nums)))
        expect = sub(scale(d, 1, power), scale(d, 1, power - 1))
        check(not rem(sub(moment, expect), CROSS), "phase moment")
    # One changed numerator must break a phase constraint.
    check(residual(rows[0], [add(nums[0], (1,))] + nums[1:]), "mutation")
    sixths = {6 * i + 3 * j + 2 * k for i, j, k in product(range(2), repeat=3)}
    for y, z in product(sixths, repeat=2):
        check(any(all(0 < abs(v) <= 22 for v in forms(x, y, z)) for x in sixths), "tail")
    print(
        "Cramer form indices (zero-based)",
        tuple(i - 3 for i in idx),
        "det degree",
        len(d) - 1,
        "positive masses 7/7, exact equalities 9/9",
    )
    print(
        "absolute masses (left endpoint display only)",
        *(digits(ev(n, left) / ev(d, left), 12) for n in nums),
    )


@cache
def winners(a, b):
    if a == b or lower(sub(b, a)) >= 0:
        return a
    check(lower(sub(a, b)) >= 0, "incomparable costs")
    return b


@cache
def zeros(x, y, z):
    return tuple(i for i, v in enumerate(forms(x, y, z)) if v == 0)


def stationary(b, j):
    # Bellman recursion on tails. Entry at k scales by q^(j-1-k).
    tails = {}
    for k in reversed(range(j)):

        def choices(i):
            return (0,) if i < 0 else (0, 2) if i < b else range(4)

        costs = {}
        for y, z in product(choices(k - 1), choices(k - 2)):
            best = None
            for x in choices(k):
                cost = add(
                    () if k == j - 1 else tails[x, y],
                    *(scale(W[f], 1, j - 1 - k) for f in zeros(x, y, z)),
                )
                best = cost if best is None else winners(best, cost)
            costs[y, z] = best
        tails = costs
    p = tails[0, 0]
    check(mul((0, -1, 1), p) == add(scale(H, 1, j), scale(G, 1, j - b - 1), F), "path identity")
    return p


@cache
def finite_path(b, j, window):
    states = {(0, 0): 0}
    check(len(window) == j, "window size")
    for k, row in enumerate(window):
        nxt = {}
        for (y, z), cost in states.items():
            for x in (0, 2) if k < b else range(4):
                v = cost + sum(row[f] for f in zeros(x, y, z))
                if (x, y) not in nxt or v < nxt[x, y]:
                    nxt[x, y] = v
        states = nxt
    return min(states.values())


def finite(k, cap, paths):
    p = tuple(min(2**i, cap) for i in range(k))
    columns = [mul(p, tuple(reversed(w + (0,) * (6 - len(w))))) for w in W]
    blank = (0,) * 6
    rows = tuple(zip(*(c + (0,) * (k + 5 - len(c)) for c in columns)))
    check(min(map(min, rows)) >= 0 and sum(map(sum, rows)) == 70 * sum(p), "degree")
    check(
        max(
            s + (0 if f == 0 else 1 if f == 1 else 2)
            for s, row in enumerate(rows)
            for f, v in enumerate(row)
            if v
        )
        == k + 4,
        "support",
    )
    size = add(*(scale(col, 1, min(f, 2)) for f, col in enumerate(columns)))
    R = (3, 9, 19, 19, 2, 18)
    check(size == mul(p, R), "archimedean cost")
    for (b, j), path in paths.items():
        padded = (blank,) * (j - 1) + rows + (blank,) * (j - 1)
        savings = poly(finite_path(b, j, padded[s : s + j][::-1]) for s in range(len(rows) + j - 1))
        ideal = mul(p, tuple(reversed(path + (0,) * (j + 5 - len(path)))))
        defect = (0,) * b + (1,)
        if j - b == 6:
            defect = add(defect, scale((1, 0, 1, 1, 0, 1), 2 * cap, k + b + 1))
        check(sub(ideal, savings) == defect, ("window loss", k, b, j))

    def penalty(tmin, tmax):
        loss = (1 - tmin) / 2 + cap * tmax ** (k - 4) * (tmax**5 - Q(2, 3)) * (1 + tmax**2) * (
            1 + tmax**3
        )
        return loss * tmax / ev(size, tmin)

    print("records, degree", k + 5, 70 * sum(p))
    return penalty


def audit():
    left, h = crossing()
    saturation(left, h)
    check(
        sub(scale(add(*W), 6, 2), add(scale(H, 6, 1), scale(G, 3), scale(F, 2, 1))) == U,
        "U reduction",
    )
    check(add(*(scale(w, 6, max(3 - f, 1)) for f, w in enumerate(W))) == V, "V reduction")
    check(HIGH**9 < 2 < LOW**10 and HIGH**5 < Q(3, 2) < LOW**6, "durations")
    paths = {ij: stationary(*ij) for ij in PHASES}
    # Compare actual finite quotients at a fixed rational near the kink.
    t = 1 / Q("1.076085075281249685")
    check((1 / HIGH) ** 5 > Q(2, 3), "positive loss factor")
    errors = []
    for k in (160, 320, 640, 650):
        penalty = finite(k, 2**64, paths)
        errors.append(penalty(t, t))
    bound = penalty(1 / HIGH, 1 / LOW)
    check(0 < bound < Q(306, 10**24) < Q(2, 10**20), "finite uniform penalty")
    print("655 penalty ceiling (upward, 24 places)", (bound * 10**24).__ceil__(), "/10^24")
    for a in (Q("0.81272134509199892"), Q("0.812721345091998919349")):
        cut = 5 / (2 * a) - 2
        check(LOW < cut < HIGH and ev(U, cut) / ev(V, cut) + bound < a, "finite bound")
    for x, y in zip(errors[:2], errors[1:3]):
        check(0 < y < x and 2 * y - x < 0, "Richardson overshoot")
        print(
            "loss, doubled-window loss, Richardson deficit (floors at 30 places)",
            *(digits(v, 30) for v in (x, y, x - 2 * y)),
        )
    print("PASS: 655 strict < 0.812721345091998919349, stationary crossing enclosed")


if __name__ == "__main__":
    audit()
