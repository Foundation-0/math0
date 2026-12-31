"""Independent oracle for the weak-combinator cube and Z/p^2Z ring bundle.

Written from scratch with zero code shared with verify_ski_diff_rings.py:
terms are held in spine form (head, args) instead of nested pairs, trees
are enumerated by compositions of the leaf budget instead of root splits,
reduction fires spine prefixes instead of walking pair trees, no-return is
checked by explicit reachability instead of DFS colouring, affine heights
use size-ordered dynamic programming instead of fuel-limited recursion,
and the ring counts use direct enumeration instead of pivot elimination.

Python 3, exact integer arithmetic only, no floats, no bare asserts.
Every check raises RuntimeError so it stays active under -O.
"""

from itertools import product

ARITY = {'I': 1, 'B': 3, 'C': 3, 'W': 2, 'K': 2, 'S': 3}

CUBE_VERTICES = 0
SUBBASES = 0
CENSUS8 = 0
PURE8 = 0
HEAD8 = 0
DIV7 = 0
PURE_T = 0
PURE_E = 0


def check(ok, label):
    if not ok:
        raise RuntimeError(label)


def power_int(a, k):
    r = 1
    for _ in range(k):
        r *= a
    return r


# ---------------------------------------------------------------- terms
# A term is (head, args): the left-associated application
# ((head a1) a2) ... ak.  An atom is (h, ()).

def atom(h):
    return (h, ())


def tsize(t):
    return 1 + sum(tsize(a) for a in t[1])


def tword(t):
    # Frontier word of atom labels, left to right, iterative.
    out = []
    stack = [t]
    while stack:
        h, args = stack.pop()
        out.append(h)
        for a in reversed(args):
            stack.append(a)
    return out


def tshow(t):
    h, args = t
    s = h
    for a in args:
        sa = tshow(a)
        s += sa if not a[1] else '(' + sa + ')'
    return s


def to_spine(nested):
    if isinstance(nested, str):
        return (nested, ())
    h, args = to_spine(nested[0])
    return (h, args + (to_spine(nested[1]),))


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
    return to_spine(t)


def tapp(t, *args):
    h, a = t
    return (h, a + tuple(args))


def tdepth_sum(t):
    # Sum of leaf depths.  In spine form the head sits at depth len(args)
    # and argument i (0-based) at depth len(args) - i.
    h, args = t
    k = len(args)
    total = k
    for i, a in enumerate(args):
        total += tdepth_sum(a) + tsize(a) * (k - i)
    return total


def tright_sum(t):
    # Sum over leaves of the number of right edges on the root path.
    total = 0
    for a in t[1]:
        total += tright_sum(a) + tsize(a)
    return total


def contract_spine(f, args):
    if f in ('I', 'K'):
        return args[0]
    if f == 'W':
        x, y = args
        return tapp(x, y, y)
    x, y, z = args
    if f == 'C':
        return tapp(x, z, y)
    if f == 'B':
        return tapp(x, tapp(y, z))
    check(f == 'S', "rule")
    return tapp(x, z, tapp(y, z))


def reducts(t):
    """All one-step reducts.  A redex is a spine prefix whose head is an
    operator with exactly its arity of arguments, or a redex inside one
    of the arguments."""
    h, args = t
    out = []
    for j in range(1, len(args) + 1):
        if h in ARITY and j == ARITY[h]:
            out.append(tapp(contract_spine(h, args[:j]), *args[j:]))
    for i, a in enumerate(args):
        for r in reducts(a):
            out.append((h, args[:i] + (r,) + args[i + 1:]))
    return out


def head_step(t):
    """Fire the saturated prefix of the left spine, keeping extra args."""
    h, args = t
    if h == 'S' and len(args) >= 3:
        return tapp(contract_spine('S', args[:3]), *args[3:])
    if h == 'K' and len(args) >= 2:
        return tapp(args[0], *args[2:])
    return None


def pure_steps(t):
    """Size-preserving S steps: yields (reduct, |x|, |y|)."""
    out = []

    def walk(node, rebuild):
        h, args = node
        if h == 'S' and len(args) >= 3 and tsize(args[2]) == 1:
            out.append((rebuild(tapp(contract_spine('S', args[:3]),
                                     *args[3:])),
                        tsize(args[0]), tsize(args[1])))
        for i, a in enumerate(args):
            walk(a, lambda r, i=i, h=h, args=args, rb=rebuild:
                 rb((h, args[:i] + (r,) + args[i + 1:])))

    walk(t, lambda r: r)
    return out


# --------------------------------------------------------- enumeration

def compositions(m, k, prefix=()):
    if k == 1:
        yield prefix + (m,)
        return
    for first in range(1, m - k + 2):
        yield from compositions(m - first, k - 1, prefix + (first,))


def catalan(j):
    c = 1
    for i in range(1, j + 1):
        c = c * (2 * j - i + 1) // i
    check(c % (j + 1) == 0, "catalan")
    return c // (j + 1)


_TREES = {}


def terms(alphabet, n):
    """All terms with n leaves over the alphabet, by compositions of the
    leaf budget n-1 among the spine arguments."""
    key = (alphabet, n)
    if key in _TREES:
        return _TREES[key]
    if n == 1:
        out = [atom(h) for h in alphabet]
    else:
        out = []
        for h in alphabet:
            for k in range(1, n):
                for comp in compositions(n - 1, k):
                    pools = [terms(alphabet, c) for c in comp]
                    for combo in product(*pools):
                        out.append((h, combo))
    _TREES[key] = out
    return out


def subsets(s):
    for bits in product((0, 1), repeat=len(s)):
        yield ''.join(c for c, b in zip(s, bits) if b)


# ------------------------------------------------------------- the cube

def cube_oracle():
    global CUBE_VERTICES
    words = {}
    for f, k in ARITY.items():
        args = tuple(atom(c) for c in 'xyz'[:k])
        words[f] = tword(contract_spine(f, args))
    counts = {}
    for s in subsets("IBCWKS"):
        # Word characterisation of the three bits.
        e = all(len(set(words[f])) == ARITY[f] for f in s)
        d = all(len(set(words[f])) == len(words[f]) for f in s)
        r = all(words[f] == sorted(words[f]) for f in s)
        # Subset characterisation, derived independently.
        e2 = 'K' not in s
        d2 = not (set(s) & set("WS"))
        r2 = not (set(s) & set("CS"))
        check((e, d, r) == (e2, d2, r2), "cube bits " + s)
        key = ''.join(str(int(x)) for x in (e, d, r))
        counts[key] = counts.get(key, 0) + 1
    check(sorted(counts.values()) == [4] * 6 + [20] * 2, "cube counts")
    check(sum(counts.values()) == 64, "cube total")
    CUBE_VERTICES = len(counts)
    # Copying a two-leaf argument inverts literal leaf order.
    w = tword(contract_spine('W', (atom('f'), parse("ab"))))
    check(w == list("fabab"), "W word")
    check(w.index('b') < len(w) - 1 - w[::-1].index('a'), "W inversion")
    # Divergence and return need three leaves in W, BW, BCW.
    for s in ("W", "BW", "BCW"):
        for n in (1, 2, 3):
            level = terms(s, n)
            loops = [t for t in level if t in reducts(t)]
            if n < 3:
                check(all(not reducts(t) for t in level), "minimum " + s)
                check(not loops, "no loop " + s)
            else:
                check([tshow(t) for t in loops] == ['WWW'],
                      "unique loop " + s)
    print("oracle cube vertices", CUBE_VERTICES, "subsets 64 rows",
          sorted(counts.values()), "W BW BCW minimum 3")


# ------------------------------------------------------- affine bounds

def bound_oracle(s, n):
    if 'I' in s:
        return n - 1
    if 'C' in s:
        return max(0, n - (2 if 'K' in s else 3))
    if s == 'K':
        return (n - 1) // 2
    if 'K' in s:
        return 1 if n == 3 else max(0, n - 3)
    return 1 if n == 4 else max(0, n - 4)


def affine_oracle():
    global SUBBASES
    for s in subsets("IBCK"):
        if not s:
            continue
        SUBBASES += 1
        limit = 6 if len(s) >= 3 else 7
        memo = {}
        for n in range(1, limit + 1):
            best = 0
            for t in terms(s, n):
                # Every step of an IBCK basis strictly shrinks the tree,
                # so reducts are already scored at smaller sizes.
                rs = reducts(t)
                h = 0 if not rs else 1 + max(memo[u] for u in rs)
                memo[t] = h
                if h > best:
                    best = h
            check(best == bound_oracle(s, n), "bound " + s + " " + str(n))
    check(SUBBASES == 15, "subbasis count")
    # B alone: zero to three leaves, one at four, n-4 thereafter.
    memo = {}
    for n in range(1, 8):
        best = 0
        for t in terms("B", n):
            rs = reducts(t)
            h = 0 if not rs else 1 + max(memo[u] for u in rs)
            memo[t] = h
            best = max(best, h)
        check(best == (1 if n == 4 else max(0, n - 4)), "B-only n-4")
    # The displayed backwards paths, checked with this engine.
    for path in ("B(B(BB)) B(BBBB) BB(BBB)B B(BB)(BB)BB B(B(BB))BBBB",
                 "KB(KBB) B(KB)(KB)B BBKB(KB)B B(BBKB)KBB "
                 "BB(BBK)BKBB B(BB)(BB)KBKBB B(B(BB))BBKBKBB"):
        ts = [parse(w) for w in path.split()]
        for x, y in zip(ts, ts[1:]):
            check(x in reducts(y), "inverse path")
    print("oracle affine 15 subbases, B-only max steps n-4 to size 7,"
          " inverse paths verified")


# ------------------------------------------------- pure-S direct check

def pure_level_oracle(n):
    global PURE_T, PURE_E
    level = terms("S", n)
    check(len(level) == catalan(n - 1), "pure catalan")
    levelset = set(level)
    adj = {}
    for t in level:
        PURE_T += 1
        steps = pure_steps(t)
        generic = sorted(tshow(u) for u in reducts(t) if tsize(u) == n)
        check(sorted(tshow(u) for u, _, _ in steps) == generic,
              "pure steps complete")
        for u, xs, ys in steps:
            check(tsize(u) == n and u in levelset, "pure reduct in level")
            check(tright_sum(u) - tright_sum(t) == 2 - xs, "right delta")
            check(tdepth_sum(u) - tdepth_sum(t) == -xs, "depth delta")
            adj.setdefault(t, []).append(u)
            PURE_E += 1
    # No return, by explicit reachability from every node.
    for t in level:
        seen = set()
        stack = list(adj.get(t, ()))
        while stack:
            v = stack.pop()
            check(v != t, "pure-S return")
            if v not in seen:
                seen.add(v)
                stack.extend(adj.get(v, ()))
    return len(level)


def pure_oracle():
    global PURE8
    total = 0
    for n in range(1, 9):
        total += pure_level_oracle(n)
        if n == 8:
            PURE8 = len(terms("S", 8))
    check(total == 626, "pure total")
    check(PURE_E == 286, "pure edges")
    check(PURE8 == 429, "pure 429")
    for word, want, delta in (("S(SS)SS", "SSS(SS)", 0),
                              ("S(S(SS)S)SS", "S(SS)SS(SS)", -2)):
        t = parse(word)
        steps = pure_steps(t)
        check(len(steps) == 1, "counterexample step count")
        u, xs, ys = steps[0]
        check(tshow(u) == want, "counterexample reduct")
        d = tright_sum(u) - tright_sum(t)
        check(d == delta == 2 - xs, "counterexample delta")
        check(d != ys + 2, "counterexample refutes |y|+2")
        check(tdepth_sum(u) - tdepth_sum(t) == -xs, "counterexample depth")
    print("oracle pure-S 626 trees sizes 1..8, 429 at size 8, 286 edges,"
          " no return by reachability, deltas 2-|x| and -|x| exact")
    print("oracle counterexamples S(SS)SS delta 0, S(S(SS)S)SS delta -2"
          " against the claim |y|+2 = 3")


# ------------------------------------------------------- SK witnesses

class BudgetExceeded(Exception):
    pass


class CycleFound(Exception):
    pass


def height_iter(root, memo, budget, depth_cap=64):
    """Iterative post-order height with a node budget, a depth cap and
    cycle detection.  Strongly normalizing trees here have height at
    most 42, so the depth cap never binds on them."""
    if root in memo:
        return memo[root]
    count = 0
    gray = {root}
    stack = [[root, reducts(root), 0, -1]]
    while stack:
        if len(stack) > depth_cap:
            raise BudgetExceeded
        frame = stack[-1]
        node, rs, i, best = frame
        if i < len(rs):
            u = rs[i]
            frame[2] += 1
            if u in gray:
                raise CycleFound
            if u in memo:
                if memo[u] > frame[3]:
                    frame[3] = memo[u]
            else:
                count += 1
                if count > budget:
                    raise BudgetExceeded
                gray.add(u)
                stack.append([u, reducts(u), 0, -1])
        else:
            h = 0 if not rs else 1 + frame[3]
            memo[node] = h
            gray.discard(node)
            stack.pop()
            if stack and h > stack[-1][3]:
                stack[-1][3] = h
    return memo[root]


def ski7_oracle():
    global DIV7
    level = terms("SK", 7)
    check(len(level) == 16896, "sk7 census")
    memo = {}
    suspects = []
    hist = {}
    for t in level:
        try:
            h = height_iter(t, memo, 300000)
        except (BudgetExceeded, CycleFound):
            suspects.append(t)
            continue
        hist[h] = hist.get(h, 0) + 1
    DIV7 = len(suspects)
    check(sorted(tshow(s) for s in suspects) == ["S(SS)SSSS", "SSS(SS)SS"],
          "sk7 divergent pair")
    check(len(level) - DIV7 == 16894, "sk7 SN count")
    check(max(hist) == 42, "sk7 max height")
    # The displayed divergence witnesses, recomputed with this engine.
    s = atom('S')
    a = parse("S(SS)S")
    d = tapp(s, a, s)
    e = tapp(s, tapp(s, s), d)
    t = parse("SSS(SS)SS")
    u = parse("S(SS)SSSS")
    check(head_step(u) == t, "entry u->t")
    v = t
    for _ in range(8):
        v = head_step(v)
        check(v is not None, "head chain")
    check(v == tapp(s, e, tapp(d, e)), "eight head steps")
    x, y, z = atom('x'), atom('y'), atom('z')
    vv = tapp(x, tapp(s, x), tapp(s, x))
    w = tapp(s, x, vv)
    v = tapp(d, x)
    for _ in range(5):
        v = head_step(v)
    check(v == tapp(x, vv, w), "D expansion")
    v = tapp(e, y, z)
    for _ in range(3):
        v = head_step(v)
    check(v == tapp(d, y, z, tapp(tapp(y, tapp(d, y)), z)), "E expansion")
    check(head_step(tapp(s, x, y, z)) == tapp(x, z, tapp(y, z)), "closure")
    print("CANON sk7 %d %d %d %d" % (len(level), len(level) - DIV7,
                                     max(hist), DIV7))
    print("oracle sk7 16896 trees, 16894 SN max height 42, divergent pair"
          " SSS(SS)SS and S(SS)SSSS with head witnesses recomputed")


def ski8_oracle():
    global CENSUS8, HEAD8
    level = terms("SK", 8)
    CENSUS8 = len(level)
    check(CENSUS8 == 109824, "sk8 census")
    check(len(set(level)) == CENSUS8, "sk8 distinct")
    pure = [t for t in level if 'K' not in tword(t)]
    check(len(pure) == PURE8 == 429, "sk8 pure count")
    check(set(pure) == set(terms("S", 8)), "sk8 pure level agreement")
    head_finite = 0
    for t in level:
        if 'K' not in tword(t):
            continue
        v = t
        for _ in range(31):
            v = head_step(v)
            if v is None:
                head_finite += 1
                break
    HEAD8 = head_finite
    check(HEAD8 == 109374, "sk8 head finite")
    check(PURE8 + HEAD8 + 21 == CENSUS8, "sk8 partition")
    print("oracle sk8 %d trees, pure-S %d direct, head-finite %d,"
          " residual 21" % (CENSUS8, PURE8, HEAD8))


def ski9_oracle():
    z = parse("SSK")
    t = tapp(z, z, z)
    check(tsize(t) == 9, "sk9 size")
    kz = tapp(atom('K'), z)
    r1 = tapp(atom('S'), z, kz, z)
    r2 = tapp(z, z, tapp(atom('K'), z, z))
    check(r1 in reducts(t), "sk9 step 1")
    check(r2 in reducts(r1), "sk9 step 2")
    check(t in reducts(r2), "sk9 step 3")
    # No one-step literal fixed tree in SK up to eight leaves.
    for n in range(1, 9):
        for u in terms("SK", n):
            check(u not in reducts(u), "no fixed point")
    print("oracle sk9 ZZZ three-step cycle recomputed; no one-step fixed"
          " tree in SK to size 8")


# ------------------------------------------------------------ the rings

def indicator_table(p, n):
    """E[a][t]: the fibre indicator, exactly 1 on its own fibre and 0
    elsewhere in R = Z/p^2Z, precomputed for every centre and point."""
    q = p * p
    centres = list(product(range(p), repeat=n))
    pts = list(product(range(q), repeat=n))
    table = []
    for a in centres:
        row = []
        for t in pts:
            h = 1
            for ti, ai in zip(t, a):
                r = 1 - pow(ti - ai, p - 1, q)
                h = h * r * r % q
            h = h * (2 - h) % q
            match = all((ti - ai) % p == 0 for ti, ai in zip(t, a))
            check(h == int(match), "indicator")
            row.append(h)
        table.append(row)
    return centres, pts, table


def ring_unary(p):
    """Unary maps R -> R, R = Z/p^2Z."""
    q = p * p
    pts = list(range(q))
    centres_t, _, E = indicator_table(p, 1)
    centres = [c[0] for c in centres_t]

    def is_congruent(f):
        return all((f[x] - f[x % p]) % p == 0 for x in pts)

    def taylor_slope(f, a):
        diff = (f[a + p] - f[a]) % q
        if diff % p:
            return None
        L = (diff // p) % p
        for b in range(p):
            if (f[a + p * b] - f[a] - p * L * b) % q:
                return None
        return L

    def is_taylor(f):
        return all(taylor_slope(f, a) is not None for a in range(p))

    # Every monomial satisfies the first-order expansion identity.
    for d in range(2 * p):
        for x in pts:
            g = (d * pow(x, d - 1, p)) % p if d else 0
            for h in range(p):
                check((pow(x + p * h, d, q) - pow(x, d, q)
                       - p * g * h) % q == 0, "monomial expansion")
    # Every enumerated Taylor map is congruent, satisfies the predicate,
    # and is reconstructed exactly by the indicator polynomial.
    per_fibre = q * p
    total = power_int(per_fibre, p)
    if total <= 20000:
        param_iter = product(range(per_fibre), repeat=p)

        def decode(params):
            return [(c % q, (c // q) % p) for c in params]
    else:
        param_iter = product(product((0, 1, p), (0, 1)), repeat=p)

        def decode(params):
            return list(params)
    taylor = set()
    done = 0
    for params in param_iter:
        fib = decode(params)
        f = tuple((fib[x % p][0] + p * fib[x % p][1] * (x // p)) % q
                  for x in pts)
        check(is_taylor(f), "taylor predicate")
        check(is_congruent(f), "taylor congruent")
        taylor.add(f)
        for x in pts:
            acc = 0
            for ai, a in enumerate(centres):
                v, L = fib[a]
                acc += E[ai][x] * (v + L * (x - a)) % q
            check(acc % q == f[x], "unary reconstruction")
        done += 1
    check(len(taylor) == done, "taylor distinct")
    if total <= 20000:
        check(done == total == power_int(p, 3 * p), "taylor count")
    # Polynomial maps are Taylor: full span enumeration when the distinct
    # map count is small, otherwise monomial identities plus a closure
    # sample.  Scope is stated in MANUSCRIPT.md.
    powers = [[pow(x, d, q) for x in pts] for d in range(2 * p)]
    if power_int(p, 3 * p) <= 100000:
        poly = {tuple(0 for _ in pts)}
        for d in range(2 * p):
            md = tuple(powers[d][x] for x in pts)
            new = set()
            for f in poly:
                for c in range(q):
                    new.add(tuple((f[x] + c * md[x]) % q for x in pts))
            poly = new
            check(all(is_taylor(f) for f in poly), "poly is Taylor")
        check(poly == taylor, "poly equals taylor")
        print("oracle ring unary p=%d full span enumeration: poly=taylor=%d"
              % (p, len(poly)))
    else:
        monos = [tuple(powers[d][x] for x in pts) for d in range(2 * p)]
        for i in range(2 * p):
            for j in range(2 * p):
                for c1, c2 in ((1, 1), (3, 5)):
                    f = tuple((c1 * monos[i][x] + c2 * monos[j][x]) % q
                              for x in pts)
                    check(is_taylor(f), "poly closure add")
            for c in (2, 7):
                f = tuple(c * monos[i][x] % q for x in pts)
                check(is_taylor(f), "poly closure scale")
        print("oracle ring unary p=%d monomial identities plus closure"
              " sample; %d Taylor maps reconstructed" % (p, done))
    # Congruent maps: full predicate enumeration at p=2, a deterministic
    # construction sample otherwise, plus exhibits both ways.
    if p == 2:
        allmaps = list(product(range(q), repeat=q))
        check(len(allmaps) == 256, "all maps")
        cong = [f for f in allmaps if is_congruent(f)]
        check(len(cong) == 64, "congruent count p2")
        check(set(cong) == taylor, "congruent equals taylor at p=2")
        check(sum(1 for f in allmaps if not is_congruent(f)) == 192,
              "congruence failures")
    else:
        for seed in range(4096):
            params = tuple((seed * 31 + i * 17 + 5) % p
                           for i in range(p * (p + 1)))
            f = tuple((params[(x % p) * (p + 1)] +
                       p * params[(x % p) * (p + 1) + 1 + x // p]) % q
                      for x in pts)
            check(is_congruent(f), "congruent construction")
        # A congruent non-Taylor map on the zero fibre: p b^2.
        f = tuple((p * (x // p) ** 2) % q if x % p == 0 else 0
                  for x in pts)
        check(is_congruent(f), "non-taylor congruent")
        check(not is_taylor(f), "non-taylor not taylor")
    # A map supported at one point violates congruence.
    f = tuple(1 if x == 0 else 0 for x in pts)
    check(not is_congruent(f), "non-congruent exhibit")
    # Jet identities on ordered pairs of Taylor maps.
    tl = sorted(taylor)
    step = max(1, len(tl) // 64)
    sample = tl[::step][:64]
    pairs = [(f, g) for f in sample for g in sample]

    def tang(f, x, h):
        return ((f[(x + p * h) % q] - f[x]) % q) // p % p

    npairs = 0
    for f, g in pairs:
        comp = tuple(g[f[x]] for x in pts)
        mul = tuple(f[x] * g[x] % q for x in pts)
        add = tuple((f[x] + g[x]) % q for x in pts)
        for x in pts:
            for h in range(p):
                check(tang(comp, x, h) ==
                      tang(g, f[x], tang(f, x, h)), "chain")
                check(tang(mul, x, h) ==
                      (f[x] * tang(g, x, h) +
                       g[x] * tang(f, x, h)) % p, "leibniz")
                check(tang(add, x, h) ==
                      (tang(f, x, h) + tang(g, x, h)) % p, "add")
        npairs += 1
    if p == 2:
        check(npairs == 4096, "jet pairs")
    print("oracle ring unary p=%d taylor %d jet pairs %d"
          % (p, len(taylor), npairs))


def ring_binary(p, n):
    """Monomial expansion, indicators and Taylor reconstruction on R^n."""
    q = p * p
    m = power_int(p, n)
    centres, pts, E = indicator_table(p, n)
    cindex = {c: i for i, c in enumerate(centres)}
    exps = list(product(range(2 * p), repeat=n))
    dirs = list(product(range(p), repeat=n))
    # Every monomial satisfies the first-order expansion at every point
    # and every increment direction.
    for alpha in exps:
        base = []
        grad = []
        for x in pts:
            b = 1
            for xi, ai in zip(x, alpha):
                b = b * pow(xi, ai, q) % q
            base.append(b)
            g = []
            for i in range(n):
                if alpha[i] == 0:
                    g.append(0)
                    continue
                v = alpha[i] % p
                for j in range(n):
                    if j == i:
                        v = v * pow(x[j], alpha[j] - 1, p) % p
                    else:
                        v = v * pow(x[j], alpha[j], p) % p
                g.append(v)
            grad.append(g)
        # Precompute per-coordinate powers of (x_i + p h_i).
        tab = [[[pow(x[i] + p * h, alpha[i], q) for h in range(p)]
                for x in pts] for i in range(n)]
        for xi, x in enumerate(pts):
            for h in dirs:
                lhs = 1
                for i in range(n):
                    lhs = lhs * tab[i][xi][h[i]] % q
                dot = sum(g * hj for g, hj in zip(grad[xi], h)) % p
                check((lhs - base[xi] - p * dot) % q == 0,
                      "binary expansion")
    # Taylor maps: full enumeration when feasible, deterministic sample
    # otherwise, each reconstructed through the indicators.
    per_fibre = q * power_int(p, n)
    total = power_int(per_fibre, m)
    check(total == power_int(p, (n + 2) * m), "taylor count formula")
    if total <= 20000:
        param_iter = product(range(per_fibre), repeat=m)
        scope = "full"
    else:
        def seeded():
            for seed in range(256):
                yield tuple((seed * 31 + i * 17 + 5) % per_fibre
                            for i in range(m))
        param_iter = seeded()
        scope = "sample256"
    # Precompute per centre and point the indicator and the difference
    # vector, so the reconstruction inner loop is pure arithmetic.
    diffs = [[tuple(tj - aj for tj, aj in zip(t, a)) for t in pts]
             for a in centres]
    done = 0
    for params in param_iter:
        fib = []
        for c in params:
            v = c % q
            rest = c // q
            slope = []
            for _ in range(n):
                slope.append(rest % p)
                rest //= p
            fib.append((v, slope))
        for ti, t in enumerate(pts):
            acc = 0
            for ci in range(m):
                v, slope = fib[ci]
                d = diffs[ci][ti]
                lin = 0
                for i in range(n):
                    lin += slope[i] * d[i]
                acc += E[ci][ti] * (v + lin) % q
            a0 = tuple(tj % p for tj in t)
            v, slope = fib[cindex[a0]]
            direct = v
            for i in range(n):
                direct += p * slope[i] * ((t[i] - a0[i]) // p)
            check(acc % q == direct % q, "binary reconstruction")
        done += 1
    print("oracle ring p=%d n=%d monomials %d points %d taylor %s %d"
          % (p, n, len(exps), len(pts), scope, done))

def witt_oracle(p):
    q = p * p
    tau = [pow(x, p, q) for x in range(p)]
    check(all(tau[x] % p == x for x in range(p)), "tau residue")
    check(all(pow(tau[x], p, q) == tau[x] for x in range(p)), "tau fixed")
    check(sorted(x for x in range(q) if pow(x, p, q) == x) == sorted(tau),
          "tau unique")
    for a in range(p):
        for b in range(p):
            check(tau[a] * tau[b] % q == tau[a * b % p], "tau mult")
            high = (tau[a] + tau[b] - tau[(a + b) % p]) % q
            check(high == (pow(a, p, q) + pow(b, p, q)
                           - pow(a + b, p, q)) % q, "carry formula")
    check(any((tau[x] + 1) % q != tau[(x + 1) % p] for x in range(p)),
          "tau nonadditive")
    cases = 0
    for s in (2, 3):
        good = 0
        for cs in product(range(q), repeat=s):
            ok = True
            for a in product(range(p), repeat=s):
                lhs = sum(c * tau[x] for c, x in zip(cs, a)) % q
                rhs = tau[sum(c * x for c, x in zip(cs, a)) % p]
                if lhs != rhs:
                    ok = False
                    break
            expect = (sum(c != 0 for c in cs) <= 1
                      and all(c in tau for c in cs))
            check(ok == expect, "witt classification")
            good += int(ok)
        check(good == 1 + s * (p - 1), "witt count")
        cases += 1
    # The formal derivative counterexample: a zero function whose formal
    # derivative is nowhere zero.
    for x in range(q):
        check(p * (pow(x, p, q) - x) % q == 0, "null function")
        check(p * (p * pow(x, p - 1, q) - 1) % q == q - p, "derivative")
    # With inputs ranging over all of R only zero works: c_1 = 1 with
    # input x_1 = p gives the sum p, which is not Teichmuller.
    check(all(p != t for t in tau) and p % q != 0, "restriction witness")
    if p == 2:
        check(tau[1] + tau[1] == 2, "binary carry")
        check((1 + 1) % p == 0, "residue add")
    # Unary maps over k: affine iff g(x) = g(0) + x (g(1) - g(0)).
    nonaffine = 0
    for g in product(range(p), repeat=p):
        if any(g[x] != (g[0] + x * (g[1] - g[0])) % p for x in range(p)):
            nonaffine += 1
    check(nonaffine == power_int(p, p) - p * p, "affine count")
    print("oracle witt p=%d carry-free cases %d counts verified"
          % (p, cases))
    return cases


def rings_oracle():
    rows = 0
    for p in (2, 3, 5):
        ring_unary(p)
        rows += 1
    for p in (2, 3, 5):
        ring_binary(p, 2)
        rows += 1
    check(rows == 6, "ring rows")
    wcases = 0
    for p in (2, 3, 5):
        wcases += witt_oracle(p)
    check(wcases == 6, "witt cases")
    print("oracle rings rows %d witt cases %d" % (rows, wcases))
    return rows, wcases


if __name__ == '__main__':
    cube_oracle()
    affine_oracle()
    pure_oracle()
    ski7_oracle()
    ski8_oracle()
    ski9_oracle()
    rows, wcases = rings_oracle()
    print("KEY vertices=%d subbases=%d census8=%d pure8=%d head8=%d"
          " div7=%d cycle9=3 ringrows=%d wittcases=%d puretrees=%d"
          " pureedges=%d" % (CUBE_VERTICES, SUBBASES, CENSUS8, PURE8,
                             HEAD8, DIV7, rows, wcases, PURE_T, PURE_E))
    print("OK")
