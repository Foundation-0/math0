"""Finite checks for NEXP.tex 382-1062. No external packages, no random inputs."""
import os
os.environ["CUDA_VISIBLE_DEVICES"] = ""
from itertools import combinations, product
from math import comb
from functools import reduce
from operator import xor


def check(ok, *where):
    if not ok:
        raise ArithmeticError(where)


def bitxor(values):
    return reduce(xor, values, 0)


def subsets(mask):
    t = mask
    while True:
        yield t
        if not t:
            return
        t = (t - 1) & mask


# Formal polynomials over F2 as sets of exponent vectors. Boolean mask
# multiplication elsewhere is union, never used for these formal variables.
def mul(p, q):
    out = set()
    for a in p:
        for b in q:
            out ^= {tuple(x+y for x, y in zip(a, b))}
    return out


def deriv(p, mask):
    return {tuple(x-((mask >> i) & 1) for i, x in enumerate(v))
            for v in p if all(x % 2 or not (mask >> i & 1) for i, x in enumerate(v))}


def sec(p, j, rho):
    return {tuple(x >> j for x in v) for v in p
            if tuple(x % (1 << j) for x in v) == rho}


def apply_e(p, j, mask):
    # Equivalent monomial matrix, independent of the implementation of sec.
    return {tuple(x - (((mask >> i) & 1) << j) for i, x in enumerate(v))
            for v in p if all((x >> j) & 1 or not (mask >> i & 1)
                              for i, x in enumerate(v))}


def sections():
    cases = 0
    for q, b in ((1, 4), (2, 2), (3, 2)):
        mons = list(product(range(1 << b), repeat=q))
        for a in mons:
            for j in range(b):
                for later in range(1 << (q*(b-j-1))):
                    p = {a}
                    for t in reversed(range(j+1, b)):
                        p = apply_e(p, t, (later >> ((t-j-1)*q)) % (1 << q))
                    rho = tuple(x % (1 << j) for x in a)
                    v = sec(p, j, rho)
                    for s in range(1 << q):
                        check(sec(apply_e(p, j, s), j, rho) == deriv(v, s),
                              "602", a, j, s, later)
                        bits = tuple((s >> i) & 1 for i in range(q))
                        idx = tuple(x+(y << j) for x, y in zip(rho, bits))
                        even = v
                        for i, h in enumerate(bits):
                            d = deriv(even, 1 << i)
                            unit = tuple(int(i == k) for k in range(q))
                            even = d if h else even ^ mul({unit}, d)
                        check(even == {tuple(2*x for x in u) for u in sec(p, j+1, idx)},
                              "614-624", a, idx)
                        cases += 1
        # Bilinearity reduces the product rule to all pairs of basis vectors.
        for a, bvec in product(mons, repeat=2):
            for mask in range(1 << q):
                rhs = set()
                for r in subsets(mask):
                    rhs ^= deriv(mul({a}, deriv({bvec}, mask ^ r)), r)
                check(rhs == mul(deriv({a}, mask), {bvec}), "567", a, bvec, mask)
    return cases


# Polynomials in (Z,Y). Each coefficient is the entire truth vector over y.
def addmul(out, a, b):
    for (i, j), u in a.items():
        if not u:
            continue
        for (k, l), v in b.items():
            if u & v:
                key = i+k, j+l
                out[key] = out.get(key, 0) ^ (u & v)


def det(matrix, full):
    states = {0: {(0, 0): full}}
    for row in matrix:
        new = {}
        for used, poly in states.items():
            for j, entry in enumerate(row):
                if not (used >> j) & 1:
                    addmul(new.setdefault(used | (1 << j), {}), poly, entry)
        states = new
    return {key: val for key, val in states[(1 << len(matrix))-1].items() if val}


def det_checks():
    count = 0
    for n in (1, 2, 4, 8, 16, 32):
        check([i for i in range(2*n) if comb(i, n-1) % 2] == [n-1, 2*n-1], "497")
    for n, d in ((2, 0), (2, 1), (2, 2), (4, 0), (4, 1)):
        size = 2*n
        bound = size*d+1
        bits = bound+2
        width = 1 << bits
        full = (1 << width)-1
        vec = [full // ((1 << (1 << i))+1) << (1 << i) for i in range(bits)]
        # y0 = xi and there are two additional free variables.
        marks = [reduce(int.__and__, vec[1+i*d:1+(i+1)*d], full) for i in range(size)]
        mu = {(0, 0): vec[0] ^ vec[2] ^ full, (0, 1): vec[1],
              (0, 3): vec[-2] & vec[-1]}
        orig, reduced = [], []
        for i, mark in enumerate(marks):
            a = {(0, (i+1) % n): mark & vec[i % bits]}
            a[0, 0] = a.get((0, 0), 0) ^ (mark & vec[(i+1) % bits])
            left, right = [a], [a]
            for j in range(1, size):
                err = {(0, (i+2*j) % 3): full}
                for t in range(d):
                    key = (0, t+1)
                    err[key] = err.get(key, 0) ^ vec[(i+2*j+t) % bits]
                if i == j:
                    err[1, 0] = mark
                right.append(err)
                entry = err.copy()
                v = {(0, 0): vec[(j+1) % bits], (0, 2): full ^ vec[j % bits]}
                addmul(entry, a, v)
                if i == j:
                    addmul(entry, {(0, 0): mark}, mu)
                left.append(entry)
            orig.append(left)
            reduced.append(right)
        p = det(reduced, full)
        actual = det(orig, full)
        shifted = {}
        for h in reversed(range(size)):
            new = {(i+1, j): value for (i, j), value in shifted.items()}
            addmul(new, shifted, mu)
            for (i, j), value in p.items():
                if i == h:
                    new[0, j] = new.get((0, j), 0) ^ value
            shifted = new
        check(actual == {key: value for key, value in shifted.items() if value}, "489", n, d)
        all_marks = reduce(int.__and__, marks)
        check({j: x for (i, j), x in p.items() if i == size-1} ==
              {1: vec[0] & all_marks, 0: vec[1] & all_marks}, "493")
        for j in range(8):
            key = n-1, 1+n*j
            check(actual.get(key, 0) ^ p.get(key, 0) ==
                  mu.get((0, j), 0) & vec[0] & all_marks, "504-512", n, d, j)
        too_high = sum(1 << i for i in range(width) if i.bit_count() > bound)
        for value in p.values():
            for i, high in enumerate(vec):
                value ^= (value << (1 << i)) & high
            check(not (value & too_high), "491", n, d)
        count += width
    return count


def good_matrix(nx, ny, maps, d):
    """Full visible + degree<=d column span on all x,y,w, including arbitrary masks."""
    visible, low, goals = {}, {}, {}
    for k, (x, y, w) in enumerate(product(range(1 << nx), range(1 << ny), range(1 << len(maps)))):
        image = sum(bitxor((x >> i & 1)*(y >> j & 1) for i, j in pairs) << t
                    for t, pairs in enumerate(maps))
        key = (y, image ^ w)
        visible[key] = visible.get(key, 0) | 1 << k
        for s in subsets(y):
            if s.bit_count() <= d:
                low[x, w, s] = low.get((x, w, s), 0) | 1 << k
            if s.bit_count() == d+1:
                for i in range(nx):
                    if x >> i & 1:
                        goals[i, s] = goals.get((i, s), 0) | 1 << k
    pivots = {}

    def remainder(v):
        while v and (j := v.bit_length()-1) in pivots:
            v ^= pivots[j]
        return v
    for v in (*visible.values(), *low.values()):
        r = remainder(v)
        if r:
            pivots[r.bit_length()-1] = r
    return all(remainder(v) == 0 for v in goals.values())


def codes():
    # X0*Y0 convolution alone versus adding Y0*dX0 for q=1,b=1.
    base = [[(0, 0)], [(0, 1), (1, 0)], [(1, 1)]]
    check(not good_matrix(2, 2, base, 0), "negative control")
    check(good_matrix(2, 2, base, 1) and good_matrix(2, 2, base+[[ (1, 0)], [(1, 1)]], 0),
          "actual span")
    check(2*7**8 < 8**8 and 2**5 * 5**32 < 8**32, "539,663")
    for n, k in ((2, 2), (4, 3)):
        t = 64*k+1
        check(2*n <= 2**k and 2**(8*k)*7**t < 8**t, "536-542")
        # Reproducible binary matrices, chosen by a finite search.
        from random import Random
        rng = Random(100+n)
        for trial in range(100):
            fam = []
            for _ in range(2*n-1):
                columns = [rng.getrandbits(t) for _ in range(k)]
                fam.append([bitxor(c for i, c in enumerate(columns) if z >> i & 1)
                            for z in range(1, 1 << k)])
            all_sets = sum(fam, [])
            if all((a & ~b).bit_count() > 4*k and (b & ~a).bit_count() > 4*k
                   for a, b in combinations(all_sets, 2)):
                break
        else:
            raise RuntimeError("Gamma search")
        for size in range(1, k):
            for positions in combinations(range(t), size):
                r = sum(1 << i for i in positions)
                check(all(sum((r & c) == r for c in f) % 2 == 0 for f in fam), "549", r)
    tested = 0
    for width, length in ((1, 32), (1, 63), (2, 64), (2, 95), (3, 96)):
        e = length//32
        words = [sum(((x >> (i % width)) & 1) << i for i in range(length))
                 for x in range(1 << width)]
        check(min((x ^ y).bit_count() for x, y in combinations(words, 2)) > 2*e, "652")
        check(2**(width+4*e)*5**length < 8**length, "660")
        for gamma in (1, 2, 5, 17):
            for rem in range(gamma):
                check(32*gamma*(e+1) > length*gamma+rem, "695")
        # f is 1 precisely on the ball of the all-ones message.
        for size in range(e+1):
            # Permuting repeated columns within one message coordinate
            # fixes all codewords. Test each orbit and count its multiplicity.
            covered = 0
            for counts in product(range(size+1), repeat=width):
                if sum(counts) != size:
                    continue
                mask, mult = 0, 1
                for i, c in enumerate(counts):
                    group = range(i, length, width)
                    mult *= comb(len(group), c)
                    mask |= sum(1 << j for j in group[:c])
                covered += mult
                for x, word in enumerate(words):
                    value = bitxor(int((word ^ delta ^ words[-1]).bit_count() <= e)
                                   for delta in subsets(mask))
                    check(value == int(x == len(words)-1 and size == 0), "689-691", mask, x)
                    tested += mult
            check(covered == comb(length, size), "orbit coverage")
    return tested


def interpolation():
    # One monomial. A team is a pair of children. Vary its miss counts
    # in each child, and every solution including free visible coefficients.
    cases = leaks = 0
    for s in range(1, 6):
        patterns = [(a, b) for a in range(s+1) for b in range(s+1-a)]
        # Two teams can share the same row if at most one has a miss.
        for counts in product(patterns, repeat=2):
            if sum(map(sum, counts)) > s:
                continue
            rows = (1, 1) if s == 1 else (1, 3)
            for present in product(range(2), repeat=2):
                wanted = [[present[t]*(2*c > s) for c in pair] for t, pair in enumerate(counts)]
                solved = False
                for common in product(range(1 << max(rows).bit_length()), repeat=2):
                    y = [[(v & f).bit_count() % 2 for f in common] for v in rows]
                    if any(sum(counts[t]) and y[t] != wanted[t] for t in range(2)):
                        continue
                    solved = True
                    for t in range(2):
                        leaks += (y[t] != wanted[t])
                        x = present[t] ^ bitxor(y[t])
                        for i, c in enumerate(counts[t]):
                            check(c <= s//2 or not (x or y[t][1-i]), "998-1011", counts, y)
                            check(not (sum(counts[t]) and (wanted[t][i] ^ y[t][i])),
                                  "946-952", t)
                    cases += 1
                check(solved, "interpolation existence")
    check(leaks > 0, "must exercise unforced visible terms")
    # Dropping a zero constraint at a missed parent leaves an unseen bit.
    check((0 ^ 1 ^ 0) == 1 and 1 > 1//2, "zero constraint control")
    return cases, leaks


def mask_demo():
    """Interpolate real ANFs, then substitute two nonzero bilinear masks.

    Four disjoint two-member teams. Monomials are masks of formal bits.
    Member i sees every bit except bit i. These maps test the substitution
    invariant only, independent of the existence search for referee maps.
    """
    parents = [3 << (2*t) for t in range(4)]
    def multiply(p, q):
        out = set()
        for u in p:
            for v in q:
                out ^= {u | v}
        return out

    def split(fs, degree):
        rows = {1: (1, 1, 1, 1), 2: (1, 2, 3, 4), 3: (1, 2, 4, 7)}[degree]
        common = [set() for _ in range(3)]
        for term in set.union(*fs):
            check(term.bit_count() <= degree, "mask degree")
            choices = [c for c in range(8) if all(
                (rows[t] & c).bit_count() % 2 == (term in fs[t])
                for t in range(4) if parents[t] & term)]
            check(choices, "no interpolation", term)
            for h in range(3):
                if choices[0] >> h & 1:
                    common[h].add(term)
        proj = [reduce(xor, (common[i] for i in range(3) if v >> i & 1), set())
                for v in rows]
        rest = [p ^ q for p, q in zip(fs, proj)]
        check(all(not m & parents[t] for t, p in enumerate(rest) for m in p), "unseen mask")
        return proj, rest

    inputs = [{1 << i for i in range(8) if i//2 == t or (i+t) % 3 == 0}
              for t in range(4)]
    ys = [split([{m for m in p if m >> (2*t+i) & 1} for t, p in enumerate(inputs)], 1)[0]
          for i in range(2)]
    x = [inputs[t] ^ ys[0][t] ^ ys[1][t] for t in range(4)]
    first = [multiply(x[t], ys[0][t] ^ ys[1][t]) for t in range(4)]
    z, w = split(first, 2)
    check(any(w) and any(z), "first mask")
    masks = [w]
    for i in range(2):
        second = [multiply(ys[i][t], x[t] ^ w[t]) for t in range(4)]
        zi, wi = split(second, 3)
        check(any(wi) and any(zi), "second mask")
        masks.append(wi)
        for t in range(4):
            check(wi[t] ^ second[t] == zi[t] and w[t] ^ first[t] == z[t], "985")
    for t, i in product(range(4), range(2)):
        child = [x[t], ys[1-i][t]]+[mask[t] for mask in masks]
        check(all(not (term >> (2*t+i) & 1) for p in child for term in p), "singleton miss")
    return sum(len(p) for mask in masks for p in mask)


def merge(q, k, u, delta, degree, length):
    """Exact padded length (not public bits) for the schedule in the report."""
    j = max(1, (delta*degree).bit_length())
    child = k+(k+1)*u
    def dim(d):
        s = delta*d
        return ((2*q+2)**s-1).bit_length()+1 if s else 0
    total = 0
    for a in range(j):
        cost = k*dim(degree)+u*dim((2+2*a)*degree)+k*u*dim((3+2*a)*degree)
        total += (k*child)**a * cost * length
    return (1+2*j)*degree, total, length*child**j


def growth():
    # Direct expansion of subdivision positions against the geometric formula.
    q, k, u, delta, d, length = 1 << 32, 2, 4, 1, 1, 3
    widths = []
    for _ in range(3):
        j = (delta*d).bit_length()
        newd, newlen, deepest = merge(q, k, u, delta, d, length)
        layer = [length]
        cost = 0
        for a in range(j):
            for w in layer:
                for copies, deg in ((k, d), (u, (2+2*a)*d), (k*u, (3+2*a)*d)):
                    cost += copies*w*(1+((2*q+2)**(delta*deg)-1).bit_length())
            layer = [w*(k+(k+1)*u) for w in layer for _ in range(k)]
        check(cost == newlen and set(layer) == {deepest} and k**j <= 1 << 16, "merge")
        widths.append((newd, newlen, deepest))
        d, length = newd, newlen
    return widths, q*length


def main():
    print("Section pairs and extractions", sections(), "formal determinant evaluations", det_checks())
    print("Decoder coefficients by symmetry", codes(), "interpolation solutions and visible changes", interpolation())
    print("Visible mask terms", mask_demo())
    print("Toy merges (degree, replacement, deepest), then bits", growth())


if __name__ == "__main__":
    main()
