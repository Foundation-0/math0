#!/usr/bin/env python3
"""Exact verifier: second-order arithmetic inside the Laver tables A_m.

Pure integers, no floats, no assert statements.  Every predicate below is a
literal first-order formula over the single operation T[x][y] = x * y, built
from earlier predicates and quantifiers over the whole table.  The intended
integer meaning is used ONLY on the right-hand side of comparisons.

Elements of A_m are 1..N, N = 2^m, with N playing the role of 0.
Intended decoding: number i <-> N - 2^i ; set S <-> -sum(2^i, i in S) mod N.
"""
import sys


def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def rejected(cond, msg):
    if cond:
        raise RuntimeError("negative control was accepted: " + msg)


# ---------------------------------------------------------------- tables
def build(N):
    """Forced recursion a*1 = a+1, a*(b+1) = (a*b)*(a+1); a from N downwards."""
    T = [None] * (N + 1)
    T[N] = list(range(N + 1))
    for a in range(N - 1, 0, -1):
        row = [0] * (N + 1)
        row[1] = a + 1
        for b in range(1, N):
            row[b + 1] = T[row[b]][a + 1]
        T[a] = row
    return T


def left_distributive(T, N):
    R = range(1, N + 1)
    for a in R:
        Ta = T[a]
        for b in R:
            Tb, Tab = T[b], T[Ta[b]]
            for c in R:
                if Ta[Tb[c]] != Tab[Ta[c]]:
                    return False
    return True


def compact(m):
    """Rows of A_m stored for one period only (exact, used for wide checks)."""
    N = 1 << m
    rows = [None] * (N + 1)
    for a in range(N - 1, 0, -1):
        row = [a + 1]
        while row[-1] != N:
            r = row[-1]
            row.append(rows[r][a % len(rows[r])])
        rows[a] = row
    return rows


# --------------------------------------------- formulas evaluated in A_m
class Model:
    def __init__(self, m, T):
        self.m, self.T, self.N = m, T, 1 << m
        N = self.N
        D = self.D = range(1, N + 1)
        # Id(e):    forall r  e*r = r
        self.Id = [e for e in D if all(T[e][r] == r for r in D)]
        # Idem(x):  forall r  x*(x*r) = x*r        Num = Idem and not Id
        self.Idem = [x for x in D if all(T[x][T[x][r]] == T[x][r] for r in D)]
        self.Num = [x for x in self.Idem if x not in self.Id]
        I = self.Idem
        # Leq(x,y): forall r  x*(y*r) = x*r        (identity is the top cut)
        self.Le = {(x, y) for x in I for y in I
                   if all(T[x][T[y][r]] == T[x][r] for r in D)}
        self.Lt = {(x, y) for (x, y) in self.Le if x != y}
        # Succ(x,y): x<y and nothing idempotent strictly between
        self.Succ = {(x, y) for (x, y) in self.Lt
                     if not any((x, w) in self.Lt and (w, y) in self.Lt for w in I)}
        # Mem(n,s): exists n' Succ(n,n') and n'*s != n*s
        self.Mem = {n: [False] + [any((n, k) in self.Succ and T[k][s] != T[n][s]
                                      for k in I) for s in D] for n in self.Num}
        # Full(u): forall n in Num, n in u
        self.Full = [u for u in D if all(self.Mem[n][u] for n in self.Num)]
        # Zero / One
        self.Zero = [n for n in self.Num if all((n, k) in self.Le for k in self.Num)]
        self.One = [k for k in self.Num if any((z, k) in self.Succ for z in self.Zero)]

    # Sub(t,w)
    def sub(self, t, w):
        return all(self.Mem[n][w] or not self.Mem[n][t] for n in self.Num)

    # Max(w): exists p ( p*u = w and forall t (t sub w -> exists q p*q = t) )
    def maxmask(self, w):
        T, D, u = self.T, self.D, self.Full[0]
        for p in D:
            if T[p][u] == w:
                img = set(T[p][1:])
                if all(t in img for t in D if self.sub(t, w)):
                    return True
        return False

    # H(c,d): c<d and exists w ( w = [c,d) and Max(w) )
    def arithmetic(self):
        Num, I, D, Mem, Lt, Le = self.Num, self.Idem, self.D, self.Mem, self.Lt, self.Le
        self.H = set()
        self.interval = {}
        for c in Num:
            for d in I:
                if (c, d) not in Lt:
                    continue
                W = [w for w in D if all(Mem[n][w] == ((c, n) in Le and (n, d) in Lt)
                                         for n in Num)]
                require(len(W) == 1, "interval mask not unique")
                self.interval[(c, d)] = W[0]
                if self.maxmask(W[0]):
                    self.H.add((c, d))
        z0 = self.Zero[0]
        # Next(c,f): Num(c), c!=0, Num(f), H(c,f), no larger cut d with H(c,d)
        self.Next = {(c, f) for c in Num for f in Num if c != z0 and (c, f) in self.H
                     and not any((f, d) in Lt and (c, d) in self.H for d in I)}
        # Pow(v): Num(v), v!=0, no x with Next(x,v)
        self.Pow = [v for v in Num if v != z0
                    and not any((x, v) in self.Next for x in Num)]
        # Val(x,v): Pow(v) and every S containing v and closed under Next has x
        closed = [S for S in D if all(Mem[b][S] or not Mem[a][S] for a, b in self.Next)]
        self.Val = {(x, v) for v in self.Pow for x in Num
                    if all(Mem[x][S] for S in closed if Mem[v][S])}
        # PDiv(u,y): y=0 or exists v (Val(y,v) and u<=v)
        self.PDiv = {(u, y) for u in self.Pow for y in Num if y == z0
                     or any((y, v) in self.Val and (u, v) in Le for v in self.Pow)}
        # Floor(u,x,y): y greatest number <= x with PDiv(u,y)
        self.Floor = {(u, x, y) for u in self.Pow for x in Num for y in Num
                      if (y, x) in Le and (u, y) in self.PDiv and not any(
                          (y, w) in Lt and (w, x) in Le and (u, w) in self.PDiv
                          for w in Num)}
        # Bit(u,x): exists y (Floor(u,x,y) and Val(y,u))
        self.Bit = {(u, x): any((u, x, y) in self.Floor and (y, u) in self.Val
                                for y in Num) for u in self.Pow for x in Num}
        self.NextPow = {(u, v) for u in self.Pow for v in self.Pow if (u, v) in Lt
                        and not any((u, w) in Lt and (w, v) in Lt for w in self.Pow)}
        self.Add = {(x, y, z) for x in Num for y in Num for z in Num
                    if any(self.carry_ok(C, x, y, z) for C in D)}
        # Dvd(x,z): every S with 0 in S, closed under s -> s+x, contains z
        self.Dvd = set()
        for x in Num:
            step = [(s, t) for (s, y, t) in self.Add if y == x]
            cl = [S for S in D if Mem[z0][S]
                  and all(Mem[t][S] or not Mem[s][S] for s, t in step)]
            for z in Num:
                if all(Mem[z][S] for S in cl):
                    self.Dvd.add((x, z))
        self.Mul = {(x, y, z) for x in Num for y in Num for z in Num if self.mul(x, y, z)}

    # Add(x,y,z): exists carry set C ...
    def carry_ok(self, C, x, y, z):
        Mem, Bit, Pow = self.Mem, self.Bit, self.Pow
        for u in Pow:
            a, b, c = Bit[(u, x)], Bit[(u, y)], Mem[u][C]
            if Bit[(u, z)] != ((a != b) != c):
                return False
            maj = (a and b) or (a and c) or (b and c)
            nxt = [v for v in Pow if (u, v) in self.NextPow]
            if maj != any(Mem[v][C] for v in nxt):
                return False
            if c and not any((w, u) in self.NextPow for w in Pow):
                return False
        return True

    # Q(x,y,z): z!=0, y|z, exists w,y' (w+x=z, Succ(y',y), y'|w)
    def q(self, x, y, z):
        return (z != self.Zero[0] and (y, z) in self.Dvd and any(
            (w, x, z) in self.Add and (k, y) in self.Succ and (k, w) in self.Dvd
            for w in self.Num for k in self.Num))

    # Mlt(x,y,z), 1<=x<y : z is least with Q(x,y,z)
    def mlt(self, x, y, z):
        return self.q(x, y, z) and not any((t, z) in self.Lt and self.q(x, y, t)
                                           for t in self.Num)

    def mul(self, x, y, z):
        z0 = self.Zero[0]
        if x == z0 or y == z0:
            return z == z0
        if x in self.One:
            return z == y
        if y in self.One:
            return z == x
        if (x, y) in self.Lt:
            return self.mlt(x, y, z)
        if (y, x) in self.Lt:
            return self.mlt(y, x, z)
        return any((k, x) in self.Succ and self.mlt(k, x, w) and (w, x, z) in self.Add
                   for k in self.Num for w in self.Num)


# ------------------------------------------------ intended meanings
def v2(c):
    v = 0
    while c % 2 == 0:
        c //= 2
        v += 1
    return v


def biane_word(w):
    """w (a mask) has the binary-partition shape of Biane Cor. 9.3?"""
    if w == 0:
        return True
    s = bin(w)[3:]                       # drop the leading 1
    s = s.lstrip("0")                    # 0^{b0}
    last = -1

    def parse(s, last):
        if s == "":
            return True
        a = last + 1
        while (1 << a) <= len(s):
            k = 1 << a
            if s[:k] == "1" * k:
                rest = s[k:]
                while True:
                    if parse(rest, a):
                        return True
                    if rest[:k] == "0" * k and len(rest) >= k:
                        rest = rest[k:]
                    else:
                        break
            a += 1
        return False
    return parse(s, last)


def check_model(M, full_comp, all_masks):
    m, N, T, D = M.m, M.N, M.T, M.D
    cnt = {}
    num = {N - (1 << i): i for i in range(m)}           # code -> integer
    idx = dict(num)
    idx[N] = m                                          # identity = top cut
    require(M.Id == [N], "Id")
    require(sorted(M.Num) == sorted(num), "Num codes")
    require(set(M.Idem) == set(idx), "Idem")
    cnt["Num"] = N
    if full_comp:
        # Comp(x,y,z): forall r x*(y*r) = z*r ; exists unique z ; idempotents agree
        for x in D:
            for y in D:
                Z = [z for z in D if all(T[x][T[y][r]] == T[z][r] for r in D)]
                require(len(Z) == 1, "composition not unique")
                require(Z[0] % N == (T[x][y % N + 1] - 1) % N, "composition value")
                if x == y:
                    require((Z[0] == x) == (x in M.Idem), "x o x = x iff Idem")
        cnt["Comp"] = N * N
    for x in M.Idem:
        for y in M.Idem:
            require(((x, y) in M.Le) == (idx[x] <= idx[y]), "Leq")
            require(((x, y) in M.Succ) == (idx[x] + 1 == idx[y]), "Succ")
    cnt["Leq"] = (m + 1) ** 2
    seen = set()
    for s in D:
        bits = 0
        for n in M.Num:
            true = ((N - s) >> num[n]) & 1 == 1
            require(M.Mem[n][s] == true, "Mem")
            bits |= (1 << num[n]) if M.Mem[n][s] else 0
        seen.add(bits)
    require(len(seen) == N, "masks <-> subsets must be a bijection")
    cnt["Mem"] = m * N
    require(M.Full == [1], "Full = generator 1")
    require([num[z] for z in M.Zero] == [0], "Zero")
    require([num[z] for z in M.One] == ([1] if m > 1 else []), "One")
    if all_masks:
        k = 0
        for w in D:
            mx = M.maxmask(w)
            require(mx == biane_word((N - w) % N), "Max vs binary partition word")
            k += mx
        cnt["Max"] = N
        cnt["maximal"] = k
    M.arithmetic()
    for c in M.Num:
        for d in M.Idem:
            i, j = idx[c], idx[d]
            true = i < j and (i == 0 or j - i <= 2 << v2(i))
            require(((c, d) in M.H) == true, "maximal-mask partition lemma")
    cnt["H"] = m * (m + 1)
    for v in M.Num:
        i = num[v]
        require((v in M.Pow) == (i > 0 and i & (i - 1) == 0), "Pow")
        for x in M.Num:
            j = num[x]
            require(((v, x) in M.Next) == (i > 0 and j == i + (2 << v2(i))), "Next")
            require(((x, v) in M.Val) == (j > 0 and i == 1 << v2(j)), "Val")
            require(((v, x) in M.Dvd) == (j == 0 or (i > 0 and j % i == 0)), "Dvd")
            if v in M.Pow:
                require(M.Bit[(v, x)] == (j & i != 0), "Bit")
    good_a = good_m = 0
    for x in M.Num:
        for y in M.Num:
            for z in M.Num:
                i, j, k = num[x], num[y], num[z]
                require(((x, y, z) in M.Add) == (i + j == k), "Add")
                require(((x, y, z) in M.Mul) == (i * j == k), "Mul")
                good_a += i + j == k
                good_m += i * j == k
    cnt["Add"] = cnt["Mul"] = m ** 3
    cnt["Add_true"], cnt["Mul_true"] = good_a, good_m
    return cnt


def main():
    out = []
    say = out.append
    say("LAVER SECOND-ORDER ARITHMETIC: exact integer verifier")
    tabs = {m: build(1 << m) for m in range(1, 11)}
    say("[1] tables from a*1=a+1 and left distributivity")
    for m in range(1, 8):
        N, T = 1 << m, tabs[m]
        require(all(T[a][1] == a % N + 1 for a in range(1, N + 1)), "a*1")
        require(left_distributive(T, N), "LD")
        say("  A_%d order %d: LD triples checked %d, period of 1 = %d"
            % (m, N, N ** 3, T[1].index(N)))
    require([tabs[m][1].index(1 << m) for m in range(1, 7)] == [1, 2, 4, 4, 8, 8],
            "first-row periods")
    say("[2] reduction homomorphisms A_{m+1} -> A_m")
    for m in range(1, 10):
        N, B, T = 1 << m, tabs[m + 1], tabs[m]
        for a in range(1, 2 * N + 1):
            Ta, Ba = T[(a - 1) % N + 1], B[a]
            for b in range(1, 2 * N + 1):
                require((Ba[b] - 1) % N + 1 == Ta[(b - 1) % N + 1], "reduction")
        say("  A_%d -> A_%d: %d products" % (m + 1, m, 4 * N * N))
    say("[3] formulas evaluated by exhaustive quantification")
    models = {}
    tot = 0
    for m in range(1, 11):
        M = models[m] = Model(m, tabs[m])
        c = check_model(M, m <= 6, m <= 8)
        n = sum(v for k, v in c.items() if k not in ("maximal", "Add_true", "Mul_true"))
        if m <= 6:
            tot += n
        say("  A_%d%s: " % (m, "" if m <= 6 else " (extension)")
            + " ".join("%s=%d" % kv for kv in c.items()) + " | instances=%d" % n)
    say("  total predicate instances A_1..A_6 = %d" % tot)
    say("[4] homomorphism threshold x -> 2^c x : A_s -> A_{c+s}, all c+s <= 14")
    yes = no = 0
    for k in range(1, 15):
        rows = compact(k)
        for c in range(0, k):
            s = k - c
            if c == 0:
                hom = True
            else:
                row = rows[(1 << c) - 1]
                hom = row == [r << c for r in range(1, (1 << s) + 1)]
            require(hom == (c == 0 or s <= 2 << v2(c)), "threshold")
            yes += hom
            no += not hom
    say("  homomorphism: %d pairs, not a homomorphism: %d pairs, all as predicted"
        % (yes, no))
    say("[5] row splitting in A_{2n}, n = 1,2,4 (b = r*2^n + j, 0<j<2^n)")
    for n in (1, 2, 4):
        N = 1 << n
        small, big = compact(n), compact(2 * n)
        size = [N if i == 0 else len(small[i]) for i in range(N)]
        for r in range(N):
            for j in range(1, N):
                b = r * N + j
                hit = big[b][size[j] - 1]
                require(hit % N == 0, "first multiple of 2^n in the row")
                g = hit // N
                require(len(big[b]) == size[j] * size[g - 1], "period product")
                require(len(big[b]) <= N, "period bound")
        say("  n=%d: %d rows, period(b) = period(j)*period(g-1) <= 2^n" % (n, N * (N - 1)))
    say("[6] negative controls")
    k = 0
    for m in (2, 3):
        N = 1 << m
        for a in range(1, N + 1):
            for b in range(1, N + 1):
                for v in range(1, N + 1):
                    if v == tabs[m][a][b]:
                        continue
                    T = [None] + [list(r) for r in tabs[m][1:]]
                    T[a][b] = v
                    ok = (all(T[x][1] == x % N + 1 for x in range(1, N + 1))
                          and left_distributive(T, N))
                    rejected(ok, "corrupted table")
                    k += 1
    say("  corrupted single entries of A_2, A_3 rejected: %d" % k)
    for N in (3, 5, 6, 7, 9, 12):
        rejected(left_distributive(build(N), N), "order %d" % N)
    say("  recursion tables of order 3,5,6,7,9,12 are not left distributive")
    k = 0
    for m in range(1, 7):
        M = models[m]
        for x in M.D:
            if x in M.Num:
                continue
            k += 1
            rejected(x != M.N and all(M.T[x][M.T[x][r]] == M.T[x][r] for r in M.D),
                     "non-idempotent number code")
    say("  non-codes rejected by Num (A_1..A_6): %d" % k)
    k = 0
    for m in range(1, 6):
        N = 1 << m
        A, B = models[m], models[m + 1]
        for y in B.D:
            for x in A.D:
                coherent = (y - 1) % N + 1 == x
                same = all(A.Mem[N - (1 << i)][x] == B.Mem[2 * N - (1 << i)][y]
                           for i in range(m))
                require(same == coherent, "coherence of masks")
                k += not coherent
    say("  incoherent mask pairs (A_{m+1},A_m), m<=5, rejected: %d" % k)
    M = models[6]
    k = sum(1 for i in range(6) for s in M.D if M.Mem[64 - (1 << i)][s] != ((s >> i) & 1 == 1))
    require(k > 0, "un-negated convention must fail")
    say("  wrong (un-negated) mask convention disagrees at %d of 384 places" % k)
    M = models[4]
    rejected(M.maxmask(16 - 0b1110), "mask {1,2,3} in A_4")
    require(M.maxmask(16 - 0b0110), "mask {1,2} in A_4")
    rejected(models[6].maxmask(64 - 0b111000), "mask {3,4,5} in A_6")
    say("  non-maximal masks {1,2,3} and {3,4,5} rejected; {1,2} accepted")
    rejected(tabs[4][1].index(16) == 8, "period of 1 in A_4 is 8")
    say("  wrong period 8 for A_4 rejected (true period 4)")
    # 2^c * 2^c = 2^(c+1) is NOT the right test for the threshold (c=2, s=5)
    require(tabs[7][4][4] == 8 and tabs[4][2][2] == 12, "square probe")
    say("  probe: 4*4=8 in A_7 although x->4x fails on A_5; 2*2=12 in A_4")
    say("ALL CHECKS PASSED")
    sys.stdout.write("\n".join(out) + "\n")


if __name__ == "__main__":
    main()
