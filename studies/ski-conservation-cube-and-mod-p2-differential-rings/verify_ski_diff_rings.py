"""Finite certificates for the weak-combinator conservation cube and the
length-two ring Z/p^2Z. Python 3, standard-library integers only.

Conventions: no floats, no imports, no bare asserts. Every check raises
RuntimeError, so all checks stay active under -O. All arithmetic is exact
int arithmetic. Output is deterministic and independent of hash seed.

Scope: every census claim here is a finite, exhaustive computation over
closed trees or finite rings. The unbounded statements are proved in
MANUSCRIPT.md; this program checks the finite certificates only.
"""

PURE_TREES = 0
PURE_EDGES = 0


def check(ok, label):
    if not ok:
        raise RuntimeError(label)


def power(a, k):
    check(k >= 0, "negative exponent")
    r = 1
    while k:
        if k % 2:
            r *= a
        a *= a
        k //= 2
    return r


def factorial(a):
    check(a >= 0, "negative factorial")
    f = 1
    for i in range(2, a + 1):
        f *= i
    return f


def catalan(j):
    # Cat_j = binom(2j, j) // (j + 1), exact integer arithmetic.
    check(j >= 0, "negative catalan")
    c = 1
    for i in range(1, j + 1):
        c = c * (2 * j - i + 1) // i
    check(c % (j + 1) == 0, "catalan divisibility")
    return c // (j + 1)


def vectors(n, q):
    if not n:
        yield ()
        return
    for u in vectors(n - 1, q):
        for x in range(q):
            yield u + (x,)


def app(t, *args):
    for x in args:
        t = t, x
    return t


def parse(word):
    stack = []
    t = None
    for x in word:
        if x == '(':
            stack.append(t)
            t = None
            continue
        if x == ')':
            x, t = t, stack.pop()
        t = x if t is None else (t, x)
    check(not stack and t is not None, "parse")
    return t


def show(t):
    if isinstance(t, str):
        return t
    a, b = t
    s = show(b)
    return show(a) + (s if isinstance(b, str) else '(' + s + ')')


def leaves(t):
    return t if isinstance(t, str) else leaves(t[0]) + leaves(t[1])


def size(t):
    return 1 if isinstance(t, str) else size(t[0]) + size(t[1])


def depth_sum(t, d=0):
    # Sum of the depths of all leaves (path length from the root).
    if isinstance(t, str):
        return d
    return depth_sum(t[0], d + 1) + depth_sum(t[1], d + 1)


def right_sum(t, r=0):
    # Sum over all leaves of the number of right edges on the root path.
    if isinstance(t, str):
        return r
    return right_sum(t[0], r) + right_sum(t[1], r + 1)


def spine(t):
    a = []
    while isinstance(t, tuple):
        t, x = t
        a.append(x)
    return t, a[::-1]


rules = dict(I="x", B="x(yz)", C="xzy", W="xyy", K="x", S="xz(yz)")
arity = dict(I=1, B=3, C=3, W=2, K=2, S=3)


def contract(f, a):
    if f == 'I' or f == 'K':
        return a[0]
    if f == 'W':
        x, y = a
        return ((x, y), y)
    x, y, z = a
    if f == 'C':
        return ((x, z), y)
    if f == 'B':
        return (x, (y, z))
    check(f == 'S', "rule")
    return ((x, z), (y, z))


def reducts(t):
    if isinstance(t, tuple):
        f, a = spine(t)
        if len(a) == arity.get(f):
            yield contract(f, a)
        l, r = t
        for v in reducts(l):
            yield v, r
        for v in reducts(r):
            yield l, v


def pure_steps(t):
    """Every size-preserving S step of a pure-S tree.

    An S step S x y z -> x z (y z) changes size by |z| - 1, so it preserves
    size exactly when z is a single leaf. Yields (reduct, |x|, |y|) for each
    such step, wherever the redex sits in the tree.
    """
    out = []

    def walk(node, rebuild):
        if isinstance(node, tuple):
            f, a = spine(node)
            if f == 'S' and len(a) == 3 and size(a[2]) == 1:
                x, y, z = a
                out.append((rebuild(((x, z), (y, z))), size(x), size(y)))
            l, r = node
            walk(l, lambda v, r=r, rb=rebuild: rb((v, r)))
            walk(r, lambda v, l=l, rb=rebuild: rb((l, v)))

    walk(t, lambda v: v)
    return out


def trees(alphabet, n):
    levels = [[], list(alphabet)]
    for m in range(2, n + 1):
        levels.append([(x, y) for i in range(1, m)
                       for x in levels[i] for y in levels[m - i]])
    return levels


def subsets(s):
    for bits in vectors(len(s), 2):
        yield ''.join(x for x, take in zip(s, bits) if take)


def vertex(s):
    return ('K' not in s, not set(s) & set("WS"), not set(s) & set("CS"))


def cube():
    words = {}
    for f, k in arity.items():
        args = 'xyz'[:k]
        rhs = contract(f, args)
        check(rhs == parse(rules[f]), "rule " + f)
        words[f] = leaves(rhs)
    counts = {}
    for s in subsets("IBCWKS"):
        flags = (all(len(set(words[f])) == arity[f] for f in s),
                 all(len(set(words[f])) == len(words[f]) for f in s),
                 all(''.join(sorted(words[f])) == words[f] for f in s))
        check(flags == vertex(s), "cube")
        key = ''.join(str(int(x)) for x in flags)
        counts[key] = counts.get(key, 0) + 1
    check(sorted(counts.values()) == [4] * 6 + [20] * 2, "vertex counts")
    check(leaves(contract('W', ('f', ('a', 'b')))) == 'fabab', "block")
    for s in ("W", "BW", "BCW"):
        for n, ts in enumerate(trees(s, 3)[1:], 1):
            loops = []
            for t in ts:
                rs = list(reducts(t))
                check(n == 3 or not rs, "minimum W")
                if t in rs:
                    loops.append(show(t))
            if n == 3:
                check(loops == ['WWW'], "unique W loop")
    print("cube", sorted(counts.items()), "W BW BCW minimum 3")


def bound(s, n):
    if 'I' in s:
        return n - 1
    if 'C' in s:
        return max(0, n - (2 if 'K' in s else 3))
    if s == 'K':
        return (n - 1) // 2
    if 'K' in s:
        return max(int(n == 3), n - 3)
    return max(int(n == 4), n - 4)


def affine():
    heights = {}

    def height(t):
        if t not in heights:
            heights[t] = max((1 + height(u) for u in reducts(t)), default=0)
        return heights[t]

    for s in subsets("IBCK"):
        if s:
            limit = 6 if len(s) >= 3 else 7
            for n, ts in enumerate(trees(s, limit)[1:], 1):
                check(max(map(height, ts)) == bound(s, n), "bound " + s)
            heights.clear()

    def inverse(path):
        ts = list(map(parse, path.split()))
        for x, y in zip(ts, ts[1:]):
            check(x in reducts(y), "inverse " + show(y))
        return ts

    cycle = inverse("B(B(BB)) B(BBBB) BB(BBB)B B(BB)(BB)BB B(B(BB))BBBB")
    seed = inverse("KB(KBB) B(KB)(KB)B BBKB(KB)B B(BBKB)KBB "
                   "BB(BBK)BKBB B(BB)(BB)KBKBB B(B(BB))BBKBKBB")
    check(cycle[-1] == app(cycle[0], *"BBBB"), "B extension")
    check(seed[-1] == app(cycle[0], *"BBKBKBB"), "BK extension")
    check(height(seed[0]) == 2 and height(cycle[0]) == 0, "seeds")
    check(parse("xyz") in reducts(parse("Cxzy")), "inverse C")
    print("affine 15 subbases, B and BK inverse paths verified")


def pure_s_check(level, n):
    """Direct exhaustive no-return check for one pure-S level.

    Every size-preserving step is enumerated, its reduct is checked to stay
    inside the same finite level, the right-edge sum delta is checked to be
    exactly 2 - |x| and the total leaf depth delta exactly -|x|, and the
    resulting directed graph is checked acyclic. Since pure-S steps never
    decrease size, any return path stays inside this finite graph, so
    acyclicity excludes return directly, with no lemma gap.
    """
    global PURE_TREES, PURE_EDGES
    levelset = set(level)
    adj = {}
    edges = 0
    for t in level:
        PURE_TREES += 1
        steps = pure_steps(t)
        generic = sorted(show(u) for u in reducts(t) if size(u) == n)
        check(sorted(show(u) for u, _, _ in steps) == generic,
              "pure steps complete")
        for u, xs, ys in steps:
            check(size(u) == n and u in levelset, "pure reduct in level")
            check(right_sum(u) - right_sum(t) == 2 - xs, "right delta 2-|x|")
            check(depth_sum(u) - depth_sum(t) == -xs, "depth delta -|x|")
            adj.setdefault(t, []).append(u)
            edges += 1
            PURE_EDGES += 1
    color = {}
    for t in level:
        if color.get(t) == 2:
            continue
        color[t] = 1
        stack = [(t, iter(adj.get(t, ())))]
        while stack:
            node, it = stack[-1]
            for u in it:
                c = color.get(u, 0)
                check(c != 1, "pure-S cycle")
                if c == 0:
                    color[u] = 1
                    stack.append((u, iter(adj.get(u, ()))))
                    break
            else:
                color[node] = 2
                stack.pop()
    return edges


def pure_s_direct():
    """Sizes 1 to 7 plus the two named counterexamples to the false claim."""
    total = 0
    for n in range(1, 8):
        level = trees("S", n)[n]
        check(len(level) == catalan(n - 1), "pure catalan")
        total += pure_s_check(level, n)
    check(total == 76, "pure edges below 8")
    for word, want, delta in (("S(SS)SS", "SSS(SS)", 0),
                              ("S(S(SS)S)SS", "S(SS)SS(SS)", -2)):
        t = parse(word)
        steps = pure_steps(t)
        check(len(steps) == 1, "counterexample unique step")
        u, xs, ys = steps[0]
        check(show(u) == want, "counterexample reduct")
        d = right_sum(u) - right_sum(t)
        check(d == delta == 2 - xs, "counterexample delta")
        check(d != ys + 2, "counterexample refutes |y|+2")
        check(depth_sum(u) - depth_sum(t) == -xs, "counterexample depth")
    print("pure-S direct sizes 1..7 trees", PURE_TREES, "edges", total,
          "acyclic, deltas exact")
    print("pure-S counterexamples S(SS)SS right delta 0 and S(S(SS)S)SS"
          " right delta -2; the claim |y|+2 predicts 3 for both")


def head(t):
    f, a = spine(t)
    if f == 'S' and len(a) >= 3:
        x, y, z = a[:3]
        return app(x, z, (y, z), *a[3:])
    if f == 'K' and len(a) >= 2:
        return app(a[0], *a[2:])
    return None


def advance(t, n):
    for _ in range(n):
        t = head(t)
        check(t is not None, "head trace")
    return t


def infinite_family():
    s = 'S'
    a = parse("S(SS)S")
    d = app(s, a, s)
    e = app(s, (s, s), d)
    t = parse("SSS(SS)SS")
    u = parse("S(SS)SSSS")
    check(head(u) == t and advance(t, 8) == app(s, e, (d, e)), "entry")
    x, y, z = "xyz"
    v = app(x, (s, x), (s, x))
    w = app(s, x, v)
    check(advance((d, x), 5) == app(x, v, w), "D")
    check(advance(app(e, y, z), 3) == app(d, y, z, ((y, (d, y)), z)), "E")
    check(head(app(s, x, y, z)) == app(x, z, (y, z)), "closure")
    return {t, u}


def excludes(start, goal):
    # A state for each distinct subtree, plus one shared auxiliary state.
    prod = {'*': set()}

    def state(v):
        if v not in prod:
            prod[v] = {v if isinstance(v, str) else (state(v[0]), state(v[1]))}
        return v

    state(start)

    def pair(a, b):
        q = (a, b) if (a, b) in prod else '*'
        prod[q].add((a, b))
        return q

    def branches(q):
        return [r for r in prod[q] if isinstance(r, tuple)]

    while True:
        old = sum(map(len, prod.values()))
        for q in prod:
            for f, z in branches(q):
                for g, y in branches(f):
                    if 'K' in prod[g]:
                        prod[q].update(prod[y])
                    for h, x in branches(g):
                        if 'S' in prod[h]:
                            prod[q].add((pair(x, z), pair(y, z)))
        if old == sum(map(len, prod.values())):
            break

    def run(v):
        if isinstance(v, str):
            return {q for q in prod if v in prod[q]}
        l, r = map(run, v)
        return {q for q in prod if any(x in l and y in r for x, y in branches(q))}

    check(start in run(start), "grammar initial")
    return start not in run(goal)


def ski():
    ts = trees("SK", 8)
    divergent = infinite_family()
    heights = {}

    def height(t, fuel):
        if t not in heights:
            check(fuel > 0, "height certificate incomplete")
            heights[t] = max((1 + height(v, fuel - 1) for v in reducts(t)),
                             default=0)
        return heights[t]

    for n, level in enumerate(ts[1:], 1):
        check(len(level) == len(set(level)) ==
              (2, 4, 16, 80, 448, 2688, 16896, 109824)[n - 1], "census")
        if n < 8:
            good = set(level) - divergent
            # Fixed order for reproducible traversal, even with hash randomization.
            hist = {}
            for t in level:
                if t in good:
                    h = height(t, 64)
                    hist[h] = hist.get(h, 0) + 1
            check(max(hist) == (0, 0, 1, 2, 4, 7, 42)[n - 1], "heights")
            check(len(level) - len(good) == 2 * int(n == 7), "divergence census")
            print("SK", n, len(level), "SN", len(good), sorted(hist.items()))
            if n == 7:
                print("CANON sk7 %d %d %d %d" % (len(level), len(good),
                                                 max(hist),
                                                 len(level) - len(good)))
    check(len(heights) == 78654, "DAG")
    # Size 8: every one of the 109,824 trees receives a direct certificate.
    pure = [t for t in ts[8] if 'K' not in leaves(t)]
    check(len(pure) == catalan(7) == 429, "pure count")
    check(set(pure) == set(trees("S", 8)[8]), "pure level")
    edges8 = pure_s_check(pure, 8)
    check(edges8 == 210, "pure edges 8")
    out = []
    finite = {}
    head_count = 0
    for t in ts[8]:
        if 'K' not in leaves(t):
            continue  # directly verified by pure_s_check above, no lemma gap
        v = t
        for j in range(31):
            v = head(v)
            if v is None:
                finite[j] = finite.get(j, 0) + 1
                head_count += 1
                break
        else:
            v = t
            for k in range(1, 4):
                rs = list(reducts(v))
                check(len(rs) == 1 and rs[0] != t, "forced prefix")
                v = rs[0]
                if excludes(v, t):
                    out.append((show(t), k))
                    break
            else:
                raise RuntimeError("unproved " + show(t))
    check((len(pure), head_count, len(out)) == (429, 109374, 21), "8 split")
    check(len(pure) + head_count + len(out) == len(ts[8]) == 109824, "8 total")
    check([sum(k == j for _, k in out) for j in (1, 2, 3)] == [18, 2, 1],
          "prefix")
    print("SK 8 109824 pure-S 429 direct edges", edges8,
          "head-finite", head_count, "grammar", len(out))
    print("SK 8 head histogram", sorted(finite.items()))
    print("grammar", out)
    z = parse("SSK")
    t = app(z, z, z)
    v = advance(t, 2)
    check(len(leaves(t)) == 9 and v == app(z, z, app('K', z, z))
          and t in reducts(v), "9 cycle")
    print("SK minima 7 divergence, 9 return")


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def monomial(t, alpha):
    v = 1
    for x, k in zip(t, alpha):
        v *= power(x, k)
    return v


def matrix_counts(p, n):
    # Evaluate monomials of separate degrees < 2p, then eliminate units.
    q = p * p
    exps = list(vectors(n, 2 * p))
    rows = [[monomial(t, a) % q for a in exps] for t in vectors(n, q)]
    counts = []
    for modulus in (q, p):
        rank = 0
        for j in range(len(exps)):
            i = next((k for k, r in enumerate(rows) if r[j] % p), None)
            if i is None:
                continue
            pivot = rows.pop(i)
            inv = next(x for x in range(1, modulus) if x * pivot[j] % modulus == 1)
            pivot = [x * inv % modulus for x in pivot]
            for k, r in enumerate(rows):
                if r[j]:
                    rows[k] = [(a - r[j] * b) % modulus
                               for a, b in zip(r, pivot)]
            rank += 1
        counts.append(rank)
        check(all(x % p == 0 for r in rows for x in r), "residual")
        rows = [[x // p for x in r] for r in rows]
    return tuple(counts)


def factorial_counts(p, n):
    vals = [0, 0]
    for a in vectors(n, p * p):
        v = sum(x // p for x in a)
        if v < 2:
            vals[v] += 1
    return tuple(vals)


def vp_int(f, p):
    # Exact p-adic valuation of a positive integer, by repeated division.
    check(f > 0, "valuation argument")
    v = 0
    while f % p == 0:
        f //= p
        v += 1
    return v


def vp_legendre(a, p):
    # Legendre's formula: v_p(a!) = sum_{k >= 1} floor(a / p^k).
    v = 0
    k = p
    while k <= a:
        v += a // k
        k *= p
    return v


def legendre_check(p, n):
    """Exact Legendre valuation statement for the factorial diagonal.

    For 0 <= alpha < p^2 the higher Legendre terms vanish, so
    v_p(alpha!) = floor(alpha / p) in {0, ..., p-1}. The diagonal entry
    prod_i alpha_i! therefore has valuation sum_i floor(alpha_i / p) in
    [0, n(p-1)]. Entries of valuation >= 2 are exactly those divisible by
    p^2; they vanish in Z/p^2Z and contribute max(0, 2 - v) = 0. Among the
    contributing entries (valuation <= 1) none is divisible by p^2.
    """
    q = p * p
    m = power(p, n)
    counts = {}
    plog = 0
    vmax = 0
    for a in vectors(n, q):
        prod = 1
        for x in a:
            fx = factorial(x)
            check(vp_int(fx, p) == vp_legendre(x, p), "legendre factorial")
            check(vp_legendre(x, p) == x // p, "legendre range")
            prod *= fx
        v = vp_int(prod, p)
        check(v == sum(x // p for x in a), "legendre product")
        check((prod % q == 0) == (v >= 2), "legendre vanishing")
        counts[v] = counts.get(v, 0) + 1
        plog += max(0, 2 - v)
        if v > vmax:
            vmax = v
    check(counts.get(0, 0) == m, "legendre v0")
    check(counts.get(1, 0) == n * m, "legendre v1")
    check(plog == 2 * m + n * m, "legendre plog")
    check(vmax == n * (p - 1), "legendre vmax")
    print("legendre", p, n, "vmax", vmax, "counts", sorted(counts.items()),
          "plog", plog)


def interpolation(p, n):
    q = p * p
    reps = list(vectors(n, p))
    for a in reps:
        for t in vectors(n, q):
            h = 1
            for x, y in zip(t, a):
                r = 1 - power(x - y, p - 1)
                h = h * r * r % q
            # Correct the value to be exactly 1 throughout its own fibre.
            h = h * (2 - h) % q
            match = all((x - y) % p == 0 for x, y in zip(t, a))
            check(h == int(match), "idempotent")
            for x, y in zip(t, a):
                check(h * (x - y) % q == ((x - y) % q if match else 0),
                      "slope")


def unary_four():
    polys = {tuple(sum(c * power(x, i) for i, c in enumerate(cs)) % 4
                   for x in range(4)) for cs in vectors(4, 4)}
    congr = set()
    diff = {}
    for f in vectors(4, 4):
        if all((f[x] - f[x + 2]) % 2 == 0 for x in range(2)):
            congr.add(f)
        for slope in vectors(2, 2):
            if all((f[(x + 2) % 4] - f[x] - 2 * slope[x % 2]) % 4 == 0
                   for x in range(4)):
                check(f not in diff, "unique slope")
                diff[f] = slope
    check(polys == congr == set(diff) and len(diff) == 64, "Z4")
    for f, a in diff.items():
        for g, b in diff.items():
            m = tuple(x * y % 4 for x, y in zip(f, g))
            c = tuple(g[x] for x in f)
            plus = tuple((x + y) % 4 for x, y in zip(f, g))
            for i in range(2):
                check(diff[m][i] == (a[i] * g[i] + f[i] * b[i]) % 2, "Leibniz")
                check(diff[c][i] == b[f[i] % 2] * a[i] % 2, "chain")
                check(diff[plus][i] == (a[i] + b[i]) % 2, "addition")
    print("Z4 unary 256 64 64 64, failures 192, jet pairs 4096")


def differences(p):
    nonlin = 0
    for g in vectors(p, p):
        h = g
        degree = 0
        while len(set(h)) != 1:
            check(degree < p - 1, "difference degree")
            h = tuple((h[(i + 1) % p] - h[i]) % p for i in range(p))
            degree += 1
        if degree <= 1:
            check(all((g[u] - g[0] - u * (g[1] - g[0])) % p == 0
                      for u in range(p)), "affine")
        else:
            nonlin += 1
            h = g
            for _ in range(degree - 2):
                h = tuple((h[(i + 1) % p] - h[i]) % p for i in range(p))
            k = (h[2] - 2 * h[1] + h[0]) % p
            check(k and all((h[(x + y) % p] - h[x] - h[y] + h[0] - k * x * y) % p == 0
                            for x, y in vectors(2, p)), "polarization")
    check(nonlin == power(p, p) - p * p, "nonlinear count")


def witt(p):
    q = p * p
    tau = [power(x, p) % q for x in range(p)]
    check(all(x % p == i and power(x, p) % q == x for i, x in enumerate(tau)),
          "lifts")
    check([x for x in range(q) if power(x, p) % q == x] == tau, "all lifts")
    for a, b in vectors(2, p):
        check(tau[a] * tau[b] % q == tau[a * b % p], "multiplicative")
        high = (tau[a] + tau[b] - tau[(a + b) % p]) % q
        check(high == (power(a, p) + power(b, p) - power(a + b, p)) % q,
              "carry")
    check(any((tau[x] + 1) % q != tau[(x + 1) % p] for x in range(p)),
          "nonadditivity")
    for n in (2, 3):
        inputs = list(vectors(n, p))
        good = 0
        for cs in vectors(n, q):
            ok = all(sum(c * tau[x] for c, x in zip(cs, a)) % q
                     == tau[dot(cs, a) % p] for a in inputs)
            check(ok == (sum(c != 0 for c in cs) <= 1
                         and all(c in tau for c in cs)),
                  "Witt classification")
            good += int(ok)
        check(good == 1 + n * (p - 1), "Witt count")
        print("carry-free", p, n, good, "of", power(q, n))
    for x in range(q):
        check(p * (power(x, p) - x) % q == 0, "null function")
        check(p * (p * power(x, p - 1) - 1) % q == q - p, "nonzero derivative")
        check((power(x + p, 2) - power(x, 2) - 2 * p * x) % q == 0, "square")
        check((power(x, p) - (x % p)) % p == 0, "Fermat")
    if p == 2:
        check(tau[1] + tau[1] == 2 and tau[0] == 0, "binary carry")


def fibre_checks(p):
    q = p * p
    # The polynomial retraction and first-order product on every pair of jets.
    for t in range(q):
        r = t * power(1 - power(t, p - 1), 2) % q
        check(r == (t if t % p == 0 else 0), "retraction")
    for a, b in vectors(2, q):
        for u, v in vectors(2, p):
            check(((a + p * u) * (b + p * v) - a * b - p * (u * b + v * a)) % q == 0,
                  "jet")
    for u, v in vectors(2, p):
        check((power(u + v, p) - power(u, p) - power(v, p)) % p == 0,
              "Frobenius")
    # Degree two and its collapse over the two-element field.
    check(power(1, 2) == 1 and power(2, 2) != 2, "single-use separation")
    if p == 2:
        check(all((x * x - x) % p == 0 for x in range(p)), "degree collapse")
    # A congruent, non-Taylor high digit on the first fibre, when possible.
    for n in (1, 2):
        if p == 2 and n == 1:
            continue

        def g(t):
            return (t[0] * t[-1]) % p

        points = list(vectors(n, p))
        check(not any(all(g(t) == dot(c, t) % p for t in points)
                      for c in points), "non-affine fibre")


def rings():
    unary_four()
    for p in (2, 3, 5):
        fibre_checks(p)
        differences(p)
        witt(p)
        for n in (1, 2):
            m = power(p, n)
            a, b = matrix_counts(p, n)
            check((a, b) == factorial_counts(p, n) == (m, n * m),
                  "invariant factors")
            legendre_check(p, n)
            interpolation(p, n)
            exps = 2 * m * m, m * (m + 1), (n + 2) * m, 2 * a + b
            check((exps[1] == exps[2]) == ((p, n) == (2, 1)), "gap")
            print("ring", p, n, "p-log", exps, "unit,p", a, b)


if __name__ == '__main__':
    cube()
    affine()
    pure_s_direct()
    ski()
    rings()
    print("KEY vertices=8 subbases=15 census8=109824 pure8=429 head8=109374"
          " div7=2 cycle9=3 ringrows=6 wittcases=6 puretrees=%d"
          " pureedges=%d" % (PURE_TREES, PURE_EDGES))
    print("OK")
