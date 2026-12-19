"""Integer and rational controls for the proofs in the accompanying note."""
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, combinations_with_replacement, permutations, product
import json
from math import ceil, comb, gcd, prod
from pathlib import Path
import sys


def check(ok, *detail):
    if not ok:
        raise RuntimeError(str(detail))


def canonical(obj):
    return (json.dumps(obj, sort_keys=True, indent=2, default=str) + "\n").encode()


def digest(obj):
    return sha256(canonical(obj)).hexdigest()


def cost(k, s, u, w):
    return max(Q(u, k+1), Q(u+w, k+s+1), Q(abs(s*u-k*w), 2*k+s))


def neighbours(k, s, w):
    a = (k-1)*w // (s+2)
    a -= (a-k+1) % 2
    return min(cost(k, s, u, w) for u in (a, a+2) if u >= 0)


def box(k, s):
    # Search the entire parity rectangle below loss 1/2, including ties.
    return min((cost(k, s, u, w), w, u)
               for w in range(s % 2, (s+2)//2+1, 2)
               for u in range((k-1) % 2, (k+1)//2+1, 2))


def winding_checks():
    cases = []
    counts = []
    for m in range(1, 41):
        stop = 2*m*(m//2)
        exceptional = []
        for k in range(1, m*m+4):
            base = neighbours(k, 2*m, 0)
            check(base == (Q(m, k+m) if k % 2 == 0 else 0), "base", m, k)
            wins = [w for w in range(2, int((2*m+2)*base)+1, 2)
                    if neighbours(k, 2*m, w) < base]
            predicted = k % 2 == 0 and k < stop and k % (2*m) != 0
            check(bool(wins) == predicted, "even strip", k, m)
            if wins:
                u = 2*(k//(2*m))+1
                check(wins[0] == 2 and cost(k, 2*m, u, 2) < base, "two", k, m)
                exceptional.append(k)
            cases.append((k, m, wins))
        check(len(exceptional) == (m-1)*(m//2) and
              max(exceptional, default=0) == max(0, stop-2), "count", m)
        counts.append(len(exceptional))
    small = []
    for s in range(1, 26):
        exceptions = []
        for k in range(1, max(54, s*s//5+5)):
            e, w, u = box(k, s)
            check(e == min(neighbours(k, s, j) for j in range(s % 2, s+1, 2)),
                  "rectangle", s, k)
            x = max(0, (u-e)/k, (u+w-e)/(k+s))
            check(x <= e and abs(k*x-u) <= e and abs((k+s)*x-u-w) <= e,
                  "rotation", k, s)
            if w != s % 2:
                exceptions.append(k)
            small.append((k, s, e, w, u))
        if s % 2:
            a, r = divmod(s, 6)
            last = 0 if s < 7 else s*(a-1)+2 if r == 1 else s*a-2
            check(max(exceptions, default=0) == last, "odd cutoff", s)
    family = []
    for q in range(5, 106, 2):
        k = 4*q+1
        s = q*k+2
        e = Q(k-4, 2*k+s)
        # Every potential tie is bounded by the first two cost inequalities.
        tied = [(w, u) for u in range(0, int(e*(k+1))+1, 2)
                for w in range(1, int(e*(k+s+1))-u+1, 2) if cost(k, s, u, w) <= e]
        check(tied == [(2*q+1, 2)] and cost(k, s, 2, 2*q+1) == e, "forced", q)
        family.append((q, k, s, e, tied))
    check(box(9, 19)[1] == 5, "odd obstruction")
    return dict(even_pairs=len(cases), counts_by_m=counts, strip_hash=digest(cases),
                rectangles=len(small), rectangle_hash=digest(small), forced_count=len(family),
                forced_first=family[0], forced_last=family[-1], forced_hash=digest(family))


def potential(distances, value, equality):
    # Legal binary histories. Bound the weight of every cycle by a potential.
    n = max(distances)
    states = [0]
    for i in range(n):
        conflict = sum(1 << (i-d) for d in distances if d <= i)
        states += [w | (1 << i) for w in states if not w & conflict]
    mask = (1 << n)-1
    blocked = sum(1 << (d-1) for d in distances)
    edges = [(w, (2*w+b) & mask, b*value.denominator-value.numerator)
             for w in states for b in (0, 1) if not (b and w & blocked)]
    h = dict.fromkeys(states, 0)
    for _ in states:
        changed = False
        for x, y, a in edges:
            if h[y] < h[x]+a:
                changed = True
                h[y] = h[x]+a
        if not changed:
            break
    check(all(h[y] >= h[x]+a for x, y, a in edges), "cycle bound", distances, value)
    if equality:
        tight = [(x, y) for x, y, a in edges if h[y] == h[x]+a]
        live = set(states)
        while live:
            nxt = {x for x, y in tight if y in live}
            if nxt == live:
                break
            live = nxt
        check(live, "tight cycle", distances)
    return len(states)


def packing_checks():
    data = []
    for d in range(1, 23):
        t = (d+2)//7
        exact = Q(2*t, 7*t+1) if t and d % 7 in (0, 2, 5) else Q(2, 7)
        if d == 2:
            exact = Q(1, 5)
        data.append((d, exact, potential({1, 3, 4, d}, exact, True)))
    for t in range(1, 129):
        period = 7*t+1
        chosen = {7*j+i for j in range(t) for i in (0, 2)}
        distances = {1, 3, 4, 7*t-2, 7*t, 7*t+2}
        check(all((x+d) % period not in chosen for x in chosen for d in distances),
              "simultaneous packing", t)
        check(max(Q(2*r+1, 7*r+5) for r in range(t+1)) <= Q(2*t, period),
              "unpaired", t)
        if t <= 3:
            potential(distances, Q(2*t, period), True)
    bounds = []
    for D in combinations(range(1, 11), 3):
        if gcd(*D) != 1:
            continue
        sums = [x+y for x, y in combinations(D, 2)]
        delta = max(Q(min(min(d*i % n, -d*i % n) for d in D), n)
                    for n in sums for i in range(n))
        S = [n for n in sums if (n*delta).denominator == 1]
        strict = [(n, ceil(n*delta)-1) for n in sums]
        for t in (1, 2, 3):
            M = max(S)
            if t*M > 14:
                continue
            forbidden = {sum(v) for v in product(S, repeat=t)}
            weak = max((t*M*delta+c)/(t*M+q) for q, c in strict+[(1, 0)])
            strong = max((t*M*delta)/(t*M+1),
                         max(((t-1)*M*delta+c)/((t-1)*M+q) for q, c in strict))
            check(strong <= weak < delta, "block ratios", D)
            potential(set(D) | forbidden, strong, False)
            bounds.append((D, t, weak, strong, S))
    old = max(Q(25+c, 58+q) for q, c in [(1, 0), (51, 21), (58, 24), (107, 46)])
    new = max(Q(25, 59), Q(21, 51), Q(24, 58), Q(46, 107))
    check((old, new) == (Q(71, 165), Q(46, 107)), "reset")
    D = {1, 50, 57, 58}
    path = [v for i in range(8) for v in (57+i, i)]
    check(all(abs(x-y) in D for i, x in enumerate(path) for y in path[i+1:i+3])
          and abs(path[-1]-path[0]) in D, "chord")
    number = [sum(all(abs(x-y) not in D for x, y in combinations(C, 2))
                  for C in combinations(path, size)) for size in (5, 6)]
    check(number[0] and not number[1], "window", number)
    residues = {x for x in range(107) if 67*x % 107 < 33}
    check(len(residues) == 33 and all((x+d) % 107 not in residues
                                      for x in residues for d in D), "lower")
    patterns = []
    for row in product((0, 1), repeat=8):
        if sum(row) != 5 or any(row[i-2] and row[i-1] and row[i] for i in range(8)):
            continue
        isolated = [i for i in range(8) if row[i] and not row[i-1] and not row[(i+1) % 8]]
        check(isolated, "isolated column")
        for r in (9, 15, 17, 55, 57):
            expanded = [row[i % 8] for i in range(2*r+8)]
            check(any(expanded[i] and not expanded[i-r] and not expanded[i+r]
                      for i in range(r, r+8)), "shift", row, r)
        patterns.append(row)
    check(len(patterns) == 8 and Q(5*115-1, 16*115) == Q(287, 920), "strict window")
    return dict(single_bans=data, simultaneous_through=128, block_tests=len(bounds),
                strict_improvements=sum(b < a for _, _, a, b, _ in bounds),
                multiple_lengths=sum(len(s) > 1 for *_, s in bounds),
                block_hash=digest(bounds), interval=[Q(33, 107), Q(287, 920)],
                tight_patterns=len(patterns), window_bound=Q(5, 16),
                window_counts_5_6=number, reset=[old, new])


def pair_matrix(A):
    pairs = list(combinations(range(len(A)), 2))
    return [[A[i][p]*A[j][q]+A[i][q]*A[j][p] for p, q in pairs] for i, j in pairs]


def matvec(A, x):
    return [sum(a*b for a, b in zip(row, x)) for row in A]


def variance_checks():
    records = []
    for n in range(3, 8):
        idx = range(n)
        perms = list(permutations(idx))
        groups = (combinations_with_replacement(perms, 3) if n == 3 else
                  ((tuple(idx), p, perms[-1-i]) for i, p in enumerate(perms[:24])))
        ell = Q(1, n-1)
        base = Q(n-1, n)
        N = comb(n, 2)
        for group in groups:
            A = [[sum(p[i] == j for p in group) for j in idx] for i in idx]
            P = pair_matrix(A)
            energy = Q(sum(a*a for row in A for a in row), 9)-1
            mean = base+energy/(2*N)
            dev = [Q(sum(row), 9)-mean for M in (P, zip(*P)) for row in M]
            var = sum(d*d for d in dev)/(2*N)
            check(sum(dev[:N]) == sum(dev[N:]) == 0, "mean")
            lower = mean+var/(1+mean)
            check(lower**2 <= mean**2+var <= 1, "mean square")
            for t in sorted({ell, ell/2, Q(1, 2)}):
                a, b = t.numerator, t.denominator
                scale = 3*b*n
                T = [[3*(b+a)-n*a*x for x in row] for row in A]
                if min(map(min, T)) < 0:
                    continue
                H = pair_matrix(T)
                m = base+t*t*(mean-base)
                residual = [Q(sum(row), scale**2)-m for M in (H, zip(*H)) for row in M]
                check(residual == [t*t*d for d in dev], "centred contraction")
                gamma = t*(n-2+2*t)/n
                improved = 1/(1+mean)-t**4/(m-gamma)
                check(improved >= Q(7, 20) and (t != ell or improved > Q(1, 2)-ell**4/(base-ell)),
                      "coefficient", n, t)
                upper = m+t**4*var/(m-gamma)
                # Certify the squared singular norm by a positive test vector.
                x = [1]*N
                for _ in range(32):
                    y = matvec(list(zip(*H)), matvec(H, x))
                    if all(v*upper.denominator**2 <= u*scale**4*upper.numerator**2
                           for u, v in zip(x, y)):
                        break
                    x = y
                else:
                    raise RuntimeError("spectral envelope")
                check(min(x) > 0, "positive vector")
                records.append((n, t, mean, var, improved, upper))
    A = [[1, 1, 0], [0, 0, 2], [1, 1, 0]]
    T = [[2-v for v in row] for row in A]
    quotients = []
    for L in [A, T]:
        H = pair_matrix(L)
        check(H[0] == H[2], "invariant pair")
        quotients.append([(x+z, y) for x, y, z in H[:2]])
    check(quotients == [[(2, 2), (2, 0)], [(8, 4), (6, 4)]], "quotients")
    check(Q(13, 16)-Q(79, 112) == Q(3, 28) < Q(1, 8), "directed")
    check(Q(1, 2)-Q(1, 16)/(Q(3, 4)-Q(1, 3)) == Q(7, 20), "uniform")
    return dict(controls=len(records), nonconstant=sum(bool(r[3]) for r in records),
                hash=digest(records), scaled_quotients=quotients, scales=[4, 16],
                directed_upper=Q(3, 28), uniform_coefficient_n3=Q(7, 20))


def deletion_bound(B, D, c):
    count = 1
    for n in range(B-c+1, B+1):
        count = ceil(Q(n*count, n-D))
    return count


def permanent_checks():
    # Projective column types, including zeros, singletons and opposite signs.
    types = [(0, 0), (0, 1), (1, 0)] + [(1, a) for a in (-2, -1, 1, 2)]
    least = {}
    cases = 0
    for B in range(3, 11):
        for cols in combinations_with_replacement(types, B):
            c = min(sum(bool(x) for x, y in cols)-1, sum(bool(y) for x, y in cols)-1,
                    sum(bool(x or y) for x, y in cols)-3)
            if c < 0:
                continue
            M = sum(a*d+b*e != 0 for (a, b), (e, d) in combinations(cols, 2))
            check(M >= (c+2)**2//4 and M >= deletion_bound(B, 2, c), "support", cols)
            least[c] = min(least.get(c, M), M)
            cases += 1
    check(least == {c: (c+2)**2//4 for c in range(8)}, "sharp support")
    for B in range(2, 31):
        for D in range(1, B+1):
            for c in range(B-D+1):
                count = deletion_bound(B, D, c)
                check(max(c+1, Q(comb(B, c), comb(B-D, c))) <= count <= comb(B, D),
                      "deletion", B, D, c)
    return dict(column_multisets=cases, minima=[least[c] for c in sorted(least)],
                six_columns=deletion_bound(6, 2, 3))


def greedy(caps, degree):
    # Allocate remaining degree of freedom to the largest coordinates first.
    left = sum(caps)-degree
    result = 1
    for b in sorted(caps, reverse=True):
        result *= 1+min(left, b)
        left -= min(left, b)
    return result


def labels(bits):
    size = len(bits)+1
    if size == 1:
        return [0]
    if size == 3:
        a, b = bits
        return [2-a-b, 1-a+b, 2*a]
    h = size//2
    return ([x+h*bits[0] for x in labels(bits[1:h])] +
            [x+h*(1-bits[0]) for x in labels(bits[h:])])


def grid_checks():
    cases = 0
    for caps in combinations_with_replacement(range(1, 6), 4):
        least = {}
        for remaining in product(*(range(b+1) for b in caps)):
            d = sum(caps)-sum(remaining)
            size = prod(v+1 for v in remaining)
            least[d] = min(least.get(d, size), size)
        for d, size in least.items():
            check(size == greedy(caps, d), "product", caps, d)
            cases += 1
    tests = {}
    for n in (2, 3, 4, 6, 8, 12, 16):
        zero = [0]*(n-1)
        start = labels(zero)
        slopes = [[y-x for x, y in zip(start, labels([int(i == j) for i in range(n-1)]))]
                  for j in range(n-1)]
        check(all(any(col) for col in slopes), "unused bit")
        for bits in product((0, 1), repeat=n-1):
            f = labels(bits)
            check(sorted(f) == list(range(n)), "private fibres", bits)
            check(f == [v+sum(a*b for a, b in zip(col, bits))
                        for v, col in zip(start, zip(*slopes))], "affinity")
        tests[n] = 2**(n-1)
    joint = []
    for sizes in ((2, 3), (3, 3), (4, 2), (3, 4)):
        for odd in (False, True):
            dims = [range(n) for n in sizes] + [range(2)]*sum(n-1 for n in sizes)
            if odd:
                dims += [range(3), range(2)]
            B = sum(len(r)-1 for r in dims)
            private = [0]*((B+1)//2+1)
            for point in product(*dims):
                ix = len(sizes)
                hits = []
                total = 0
                for i, n in enumerate(sizes):
                    f = labels(point[ix:ix+n-1])
                    ix += n-1
                    hits.extend(point[i] == a for a in f[:-1])
                    total += point[i]-f[-1]
                if odd:
                    x, y = point[ix:]
                    hits.extend((x-y == 0, x-y == 1))
                    total += x+2*y-2
                hits.append(total == 0)
                check(len(hits) == len(private) and any(hits), "joint cover", point)
                if sum(hits) == 1:
                    private[hits.index(True)] += 1
            check(min(private) > 0, "private point")
            joint.append((sizes, odd, private))
    return dict(boxes=cases, fibres=tests, combined=joint)


def verify():
    report = dict(schema="portfolio.peel.1", windings=winding_checks(), packing=packing_checks(),
                  spectral=variance_checks(), permanents=permanent_checks(), grids=grid_checks())
    data = canonical(report)
    if len(sys.argv) == 3 and sys.argv[1] == "--check":
        check(Path(sys.argv[2]).read_bytes() == data, "certificate mismatch")
    elif len(sys.argv) == 1:
        target = Path(__file__).with_name("SOP27_1337_PORTFOLIO_PEEL_CERT.json")
        if target.exists():
            check(target.read_bytes() == data, "certificate mismatch")
        else:
            target.write_bytes(data)
    else:
        raise RuntimeError("expected no arguments or --check FILE")
    print("PASS", sha256(data).hexdigest())


if __name__ == "__main__":
    verify()
