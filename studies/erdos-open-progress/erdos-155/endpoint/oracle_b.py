"""Oracle B for Erdos #155 (pure Python, exact integers, no floats, no assert statements).

Independent of oracle_a.c (no shared code). Method:
  * F(N) is computed directly and incrementally: F(N) = F(N-1) + 1 iff some Sidon subset of
    [1, N] of size F(N-1) + 1 exists (any such set must contain 1 and N).
  * L_t is read off from F: L_t = min{N : F(N) >= t} - 1.
  * Local(m, h) is tested on an actual two-ended configuration R = P u (BIG - Q) with BIG large,
    checking the Sidon property of the union and the split counts directly on R.
Output is a canonical text stream compared byte-for-byte with oracle A.
"""
import itertools
import sys

TMAX = 11
MLOC = 4
KMAX = 23


def sidon(xs):
    seen = set()
    xs = list(xs)
    for i in range(len(xs)):
        for j in range(i, len(xs)):
            s = xs[i] + xs[j]
            if s in seen:
                return False
            seen.add(s)
    return True


def exists_sidon_with_ends(n, size, lmin):
    """Is there a Sidon set of `size` elements in [1, n] containing 1 and n?
    lmin[r] = least length of an r-element Sidon set (known for r < size)."""
    if size == 1:
        return n == 1
    if size == 2:
        return n >= 2
    span = n - 1
    found = [False]

    def rec(last, count, diffmask):
        # marks so far: 1 = first, ..., last ; plus n is pre-placed. count = interior+first placed
        if count == size - 1:
            found[0] = True
            return
        remaining_after = size - count  # marks still to place including n
        x = last + 1
        while x < n:
            if n - x < lmin[remaining_after]:
                return
            # new differences
            ok = True
            newmask = 0
            d_end = n - x
            bit = 1 << d_end
            if diffmask & bit:
                ok = False
            else:
                newmask |= bit
            if ok:
                for y in marks[:count]:
                    b = 1 << (x - y)
                    if (diffmask & b) or (newmask & b):
                        ok = False
                        break
                    newmask |= b
            if ok and (x - 1) >= lmin[count + 1]:
                marks[count] = x
                rec(x, count + 1, diffmask | newmask)
                if found[0]:
                    return
            x += 1

    marks = [0] * (size + 1)
    marks[0] = 1
    rec(1, 1, 1 << span)
    return found[0]


def compute_F(nmax_marks):
    F = {1: 1}
    lmin = {1: 0}
    n = 1
    while True:
        n += 1
        prev = F[n - 1]
        if prev + 1 <= nmax_marks and exists_sidon_with_ends(n, prev + 1, lmin):
            F[n] = prev + 1
            lmin[prev + 1] = n - 1
        else:
            F[n] = prev
        if F[n] == nmax_marks:
            return F, lmin, n


def local_ok_direct(m, h, P, Q, mixed):
    big = 10 * h + 10
    R = sorted(set(P) | set(big - q for q in Q))
    if 0 not in P or 0 not in Q:
        return False
    if any(p < 0 or p > h for p in P) or any(q < 0 or q > h for q in Q):
        return False
    if not sidon(R):
        return False
    if mixed:
        for i in range(h + 2):
            j = h + 1 - i
            c = sum(1 for r in R if r <= i - 1 or r >= big - j + 1)
            if c < m + 1:
                return False
    else:
        if len(P) < m + 1 or len(Q) < m + 1:
            return False
    return True


def sidon_sets_with_zero(h, size):
    out = []
    for rest in itertools.combinations(range(1, h + 1), size - 1):
        s = (0,) + rest
        mask = 0
        good = True
        for a, b in itertools.combinations(s, 2):
            bit = 1 << (b - a)
            if mask & bit:
                good = False
                break
            mask |= bit
        if good:
            out.append((s, mask))
    return out


def local_feasible(m, h, mixed):
    sets = sidon_sets_with_zero(h, m + 1)
    for P, mp in sets:
        for Q, mq in sets:
            if mp & mq:
                continue
            if local_ok_direct(m, h, P, Q, mixed):
                return True
    return False


def parse_list(s):
    try:
        return [int(x) for x in s.split(",")]
    except ValueError:
        return None


def main():
    if len(sys.argv) < 2:
        sys.stderr.write("usage: oracle_b.py claims_file\n")
        return 2
    F, lmin, nmax = compute_F(TMAX)
    L = {t: lmin[t] for t in range(1, TMAX + 1)}
    out = []
    out.append("SECTION L")
    for t in range(1, TMAX + 1):
        out.append("L t=%d len=%d" % (t, L[t]))
    out.append("SECTION F nmax=%d" % nmax)
    for N in range(1, nmax + 1):
        out.append("F N=%d val=%d" % (N, F[N]))

    out.append("SECTION REFORM")
    reform_all = True
    for k in range(1, KMAX + 1):
        cnt, maxN, agree = 0, 0, True
        for N in range(1, nmax - k + 1):
            bad = F[N + k] - F[N] >= 2
            s = F[N]
            pred = s + 2 <= TMAX and L[s + 1] >= N and L[s + 2] <= N + k - 1
            if bad != pred:
                agree = False
            if bad:
                cnt += 1
                maxN = N
        reform_all = reform_all and agree
        out.append("REFORM k=%d bad=%d maxbadN=%d agree=%d" % (k, cnt, maxN, 1 if agree else 0))

    out.append("SECTION LOCAL")
    c = {}
    for m in range(1, MLOC + 1):
        h = 1
        while not local_feasible(m, h, True):
            h += 1
        w = 1
        while not local_feasible(m, w, False):
            w += 1
        c[m] = h
        out.append("LOCAL m=%d c=%d w=%d" % (m, h, w))
    subsets = [s for r in range(0, 4) for s in itertools.combinations(range(3), r)]
    subsets.sort(key=lambda s: sum(1 << b for b in s))
    pcount = 0
    for P in subsets:
        for Q in subsets:
            if len(P) and len(Q) and local_ok_direct(1, 2, P, Q, True):
                pcount += 1
                out.append("PATTERN m=1 h=2 P=%s Q=%s" % (",".join(map(str, P)), ",".join(map(str, Q))))
    out.append("PATTERNS m=1 h=2 count=%d" % pcount)

    out.append("SECTION BOUND")
    bound_all = True
    for k in range(1, KMAX + 1):
        cand = [m for m in range(1, MLOC + 1) if c[m] >= k]
        M = min(cand) if cand else 0
        big = [F[N + k] - F[N] for N in range(1, nmax - k + 1) if N >= k]
        small = [F[N + k] - F[N] for N in range(1, nmax - k + 1) if N < k]
        mx = max(big) if big else -1
        ms = max(small) if small else -1
        ok = M > 0 and mx <= M
        bound_all = bound_all and ok
        out.append("BOUND k=%d M=%d max_inc_N_ge_k=%d max_inc_N_lt_k=%d ok=%d" % (k, M, mx, ms, 1 if ok else 0))
    exc_all = True
    for k in range(2, KMAX + 1):
        running = 0
        for X in range(1, nmax - k + 1):
            if F[X + k] >= F[X] + 2:
                running += 1
            if running > (k - 2) * (F[X] + 1):
                exc_all = False
    out.append("EXCEPTIONAL_BOUND ok=%d" % (1 if exc_all else 0))

    out.append("SECTION CLAIMS")
    npos = nneg = pospass = negpass = badlines = 0
    with open(sys.argv[1]) as fh:
        for raw in fh:
            line = raw.rstrip("\r\n")
            if not line or line.startswith("#"):
                continue
            parts = line.split()
            if len(parts) < 4:
                badlines += 1
                continue
            cid, ex, ty, args = parts[0], parts[1], parts[2], parts[3:]
            val = False
            if ty == "SIDON":
                xs = parse_list(args[0])
                val = bool(xs) and sidon(xs)
            elif ty == "LVAL":
                t, v = int(args[0]), int(args[1])
                val = t in L and L[t] == v
            elif ty == "FVAL":
                N, v = int(args[0]), int(args[1])
                val = N in F and N <= nmax and F[N] == v
            elif ty == "LOCALFEAS":
                val = local_feasible(int(args[0]), int(args[1]), True)
            elif ty == "LOCALWIT":
                P, Q = parse_list(args[2]), parse_list(args[3])
                val = bool(P) and bool(Q) and len(set(P)) == len(P) and len(set(Q)) == len(Q) \
                    and local_ok_direct(int(args[0]), int(args[1]), P, Q, True)
            elif ty == "INC":
                N, k, d = int(args[0]), int(args[1]), int(args[2])
                val = N >= 1 and N + k <= nmax and F[N + k] - F[N] <= d
            elif ty == "GLOBALINC":
                k, d, nmin = int(args[0]), int(args[1]), int(args[2])
                val = all(F[N + k] <= F[N] + d for N in range(nmin, nmax - k + 1))
            elif ty == "RULER":
                ln, xs = int(args[0]), parse_list(args[1])
                val = bool(xs) and min(xs) == 0 and max(xs) == ln and sidon(xs)
            else:
                badlines += 1
                continue
            expT = ex == "T"
            ok = val == expT
            if expT:
                npos += 1
                pospass += ok
            else:
                nneg += 1
                negpass += ok
            out.append("CLAIM %s type=%s computed=%s expected=%s verdict=%s %s" % (
                cid, ty, "TRUE" if val else "FALSE", "TRUE" if expT else "FALSE",
                "ACCEPT" if val else "REJECT", "PASS" if ok else "FAIL"))
    allok = reform_all and bound_all and exc_all and pospass == npos and negpass == nneg and badlines == 0
    out.append("SUMMARY reform=%d bound=%d exceptional=%d positive=%d/%d negative_controls=%d/%d badlines=%d ALL=%s" % (
        1 if reform_all else 0, 1 if bound_all else 0, 1 if exc_all else 0, pospass, npos, negpass, nneg,
        badlines, "PASS" if allok else "FAIL"))
    sys.stdout.write("\n".join(out) + "\n")
    return 0 if allok else 1


if __name__ == "__main__":
    sys.exit(main())
