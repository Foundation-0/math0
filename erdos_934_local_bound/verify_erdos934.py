#!/usr/bin/env python3
"""Exact verifier, Erdos 934 (stdlib only, integers/Fractions only, no search code imported).
Checks finite instances, the algebra used in ERDOS934_LOCAL_BOUND_AND_SPECTRAL_PROOF.md, and negative controls.
It does NOT replace the written proofs: finite checks cannot establish the 'for all d,t' statements."""
import sys
from fractions import Fraction as Fr
from itertools import combinations, product

FAILS = []
def need(ok, msg):
    print(("PASS " if ok else "FAIL ") + msg)
    if not ok:
        FAILS.append(msg)

class Bad(Exception):
    pass

def build(n, edges):
    seen, adj = set(), [0] * n
    for a, b in edges:
        if a == b: raise Bad("loop")
        if not (0 <= a < n and 0 <= b < n): raise Bad("range")
        k = (min(a, b), max(a, b))
        if k in seen: raise Bad("parallel edge")
        seen.add(k); adj[a] |= 1 << b; adj[b] |= 1 << a
    return adj

def bits(x):
    while x:
        l = x & -x
        yield l.bit_length() - 1
        x ^= l

def ball(adj, v, r):
    b = fr = 1 << v
    for _ in range(r):
        nx = 0
        for w in bits(fr): nx |= adj[w]
        fr = nx & ~b
        if not fr: break
        b |= fr
    return b

def oracle(n, edges, d, t):
    """Raise Bad unless simple, max degree <= d, and every two edges have endpoints at distance <= t-1."""
    adj = build(n, edges)
    if any(a.bit_count() > d for a in adj): raise Bad("degree")
    B = [ball(adj, v, t - 1) for v in range(n)]
    full = (1 << n) - 1
    for a, b in edges:
        T = full & ~(B[a] | B[b])          # edge f is far from ab iff both ends lie in T
        for x in bits(T):
            if adj[x] & T: raise Bad("far edges")
    return len(edges)

def pairwise(n, edges, d, t):
    """Second, independent implementation: BFS distance table and explicit loop over edge pairs."""
    nb = [[] for _ in range(n)]
    for a, b in edges: nb[a].append(b); nb[b].append(a)
    if max(map(len, nb), default=0) > d: return False
    INF = n + t + 1; D = []                  # INF exceeds any real distance (<= n-1) and t-1
    for s in range(n):
        r = [INF] * n; r[s] = 0; q = [s]
        for x in q:
            for y in nb[x]:
                if r[y] == INF: r[y] = r[x] + 1; q.append(y)
        D.append(r)
    return all(min(D[a][x], D[a][y], D[b][x], D[b][y]) <= t - 1 for (a, b), (x, y) in combinations(edges, 2))

def rejects(n, edges, d, t, why):
    try: oracle(n, edges, d, t)
    except Bad as e: return str(e) == why
    return False

# ---------- bounds proved in the notes ----------
def R(d, t): return sum((d-1)**i for i in range(t-1))
def tree_edges(d, t): return d * sum((d-1)**i for i in range(t))              # |E(T_{t,d})|
def T1(d, t): return tree_edges(d, t) + Fr(d * (d-1)**(t-1), 2)                 # Theorem 1 global form
def CCJK(d, t): return Fr(3, 2) * tree_edges(d, t)                              # CCJK22, Prop. 13 displayed bound
def edgeball(d, t): return 1 + 2 * sum((d-1)**i for i in range(1, t+1))
def ub(d, t): return min(T1(d, t).__floor__(), edgeball(d, t))

def is_prime(q):
    """Trial division, integers only. The projective-plane builder pg(q) covers prime orders only."""
    if q < 2: return False
    p = 2
    while p * p <= q:
        if q % p == 0: return False
        p += 1
    return True

def local_ok(n, edges, d, t):
    """Admissibility plus every displayed step of the proof of Theorem 1, at every non-isolated u.
    Checks individual free-edge charges F(xy) >= F and the intermediate inequalities in (4),
    not only the final bound. Returns False on any inadmissible input."""
    adj = build(n, edges); m = len(edges)
    # admissibility gate: no two edges at distance >= t (same condition as oracle)
    B = [ball(adj, v, t - 1) for v in range(n)]
    full = (1 << n) - 1
    for a, b in edges:
        T = full & ~(B[a] | B[b])
        for x in bits(T):
            if adj[x] & T: return False
    for u in range(n):
        k = adj[u].bit_count()
        if k == 0: continue
        S = ball(adj, u, t-1); inner = ball(adj, u, t-2); L = S & ~inner; out = full & ~S
        Bv = [ball(adj, v, t-2) for v in bits(adj[u])]
        w = {z: sum(b >> z & 1 for b in Bv) for z in bits(L)}
        E1 = sum(1 for a, b in edges if (inner >> a & 1) or (inner >> b & 1))
        eL = sum(1 for a, b in edges if (L >> a & 1) and (L >> b & 1))
        o = {z: (adj[z] & out).bit_count() for z in w}; l = {z: (adj[z] & L).bit_count() for z in w}
        free = [(a, b) for a, b in edges if (out >> a & 1) and (out >> b & 1)]
        rho = {x: sum(w[z] for z in bits(adj[x] & S)) for x in bits(out)}   # KeyError here would refute N(x)&S <= L
        s = {x: (adj[x] & S).bit_count() for x in rho}
        phi = {x: (adj[x] & out).bit_count() for x in bits(out)}
        th = Fr(k, d); F = 2*th/(2-th); lam = F + 1
        if not (E1 <= k*R(d, t) and sum(w.values()) <= k*(d-1)**(t-2) and min(w.values(), default=1) >= 1): return False
        if not all(o[z] + l[z] <= d-1 for z in w): return False
        if not (m == E1 + eL + sum(o.values()) + len(free)): return False
        if not all(rho[a] + rho[b] >= k for a, b in free): return False                              # Claim
        # individual free-edge charges F(xy) >= F (not only the aggregate sum)
        for a, b in free:
            xi_a = rho[a] - s[a]; xi_b = rho[b] - s[b]
            F_ab = (Fr(s[a]) + lam*xi_a) / phi[a] + (Fr(s[b]) + lam*xi_b) / phi[b]
            if F_ab < F: return False
        if not F*len(free) <= sum(s[x] + lam*(rho[x]-s[x]) for x in rho): return False               # (3)
        # intermediate inequalities in (4), not only the final bound
        step1 = k*R(d, t) + sum(Fr(l[z], 2) + (1 + 1/F)*w[z]*o[z] for z in w)
        if not m <= step1: return False                                                               # (4) first <=
        step2_lhs = sum(Fr(l[z], 2) + (1 + 1/F)*w[z]*o[z] for z in w)
        step2_rhs = (1 + 1/F)*(d-1)*sum(w.values())
        if not step2_lhs <= step2_rhs: return False                                                   # (4) second <=
        if not m <= k*R(d, t) + (d + Fr(k, 2))*(d-1)**(t-1): return False                            # (4) final bound
    return True

# ---------- graphs ----------
def cyc(n): return n, [(i, (i+1) % n) for i in range(n)]
def odd4():
    V = [frozenset(c) for c in combinations(range(7), 3)]
    return 35, [(i, j) for i, j in combinations(range(35), 2) if not V[i] & V[j]]
def m23():
    g = 0b101011100011; rows = [g << i for i in range(12)]; words = [0]
    for r in rows: words += [w ^ r for w in words]
    code = [w | ((w.bit_count() & 1) << 23) for w in words]
    oct_ = [w for w in code if w.bit_count() == 8]
    V = [w for w in oct_ if not w >> 23 & 1]
    return len(oct_), len(V), [(i, j) for i, j in combinations(range(len(V)), 2) if not V[i] & V[j]]
def pg(q):
    """Projective plane PG(2,q) incidence, prime orders q only (tested q in {2,3}).
    Modular arithmetic in Z/qZ is a field only when q is prime; prime powers are not covered."""
    if not is_prime(q): raise Bad("q not prime")
    P = [p for p in product(range(q), repeat=3) if any(p) and next(x for x in p if x) == 1]
    return P, [[sum(a*b for a, b in zip(p, r)) % q == 0 for r in P] for p in P]
def tensor(n, E, q):
    P, I = pg(q); N = len(P)
    return n*N, [(a*N+i, b*N+j) for a, b in E for i in range(N) for j in range(N) if I[i][j]]
def c5blow(k): return 5*k, [(i*k+a, (i+1) % 5*k+b) for i in range(5) for a in range(k) for b in range(k)]

def main():
    print("== 1. calibration: known graphs re-verified (not new)")
    n, E = odd4(); need(oracle(n, E, 4, 3) == 70 and pairwise(n, E, 4, 3), "odd graph O4: d=4 t=3 edges=70 (so h_3(4)>=71)")
    O, n2, E2 = m23(); need(O == 759 and n2 == 506 and oracle(n2, E2, 15, 3) == 3795, "M23 graph: 506 vertices d=15 t=3 edges=3795")
    need(Fr(3795, 15**3) == Fr(253, 225), "3795/15^3 = 253/225")
    n3, E3 = tensor(2, [(0, 1)], 3); need(oracle(n3, E3, 4, 3) == 52, "PG(2,3) incidence: d=4 t=3 edges=52")
    n4, E4 = tensor(n, E, 2); need(oracle(n4, E4, 12, 3) == 1470, "tensor lift O4 x ER_2: d=12 t=3 edges=1470")
    fam = [(n, E, 4, 3), (n2, E2, 15, 3), (n3, E3, 4, 3), (n4, E4, 12, 3)]
    for k in (1, 2, 3, 4):
        a, b = c5blow(k); need(oracle(a, b, 2*k, 2) == 5*k*k, f"C5 blow-up k={k}: d={2*k} t=2 edges={5*k*k}"); fam.append((a, b, 2*k, 2))
    a, b = cyc(7); need(oracle(a, b, 2, 3) == 7, "C7: d=2 t=3 edges=7"); fam.append((a, b, 2, 3))
    a, b = cyc(9); need(oracle(a, b, 2, 4) == 9, "C9: d=2 t=4 edges=9"); fam.append((a, b, 2, 4))

    print("== 2. Theorem 1 and every step of its proof on instances")
    need(all(len(e) <= T1(d, t) and len(e) <= edgeball(d, t) for _, e, d, t in fam), "Theorem 1 and edge-ball bound hold on all family graphs")
    need(all(local_ok(v, e, d, t) for v, e, d, t in fam), "all proof steps hold at every vertex of all family graphs")
    need(T1(4, 3) == 70 and tree_edges(4, 3) == 52, "Theorem 1 at d=4,t=3 is 52+18 = 70 = |E(O4)|, so h_3(4) = 71")
    need(all(T1(2, t) == 2*t+1 and oracle(*cyc(2*t+1), 2, t) == 2*t+1 for t in range(2, 30)), "Theorem 1 attained by C_(2t+1), d=2, t=2..29")
    pairs = list(combinations(range(6), 2)); cnt = 0; ok = True; agree = True
    for mask in range(1, 1 << 15):
        e = [pairs[i] for i in bits(mask)]; adj = build(6, e); d = max(x.bit_count() for x in adj)
        for t in (2, 3, 4):
            try: oracle(6, e, d, t); good = True
            except Bad: good = False
            if mask % 37 == 0 and good != pairwise(6, e, d, t): agree = False
            if good:
                cnt += 1
                if not (len(e) <= T1(d, t) and local_ok(6, e, d, t)): ok = False
    need(ok, f"exhaustive: all labelled graphs on 6 vertices, t=2,3,4; {cnt} admissible (graph,t) cases")
    need(agree, "two distance implementations agree on the sampled cases")

    print("== 3. algebra of Lemma 1 and Theorem 1 (exact)")
    G = [Fr(i, 7) for i in range(1, 8)]
    def H(P, Q, T): return P*(1-Q) + Q - (4/T-1)*Q*(T-Q)
    need(all(P*Q*(1/P+1/Q+(4/T-1)*(P+Q-T)/P-4/T) == H(P, Q, T) and H(T-Q, Q, T) == (2*Q-T)**2/T
             and H(Q, Q, T) == Q*(2*Q-T)*(2-T)/T for P in G for Q in G for T in G),
         "three polynomial identities on a 7x7x7 grid (degree < 7 in each variable, so identities)")
    g = [Fr(i, 24) for i in range(1, 25)]; bad = 0
    for th in g[::3] + [Fr(1)]:
        T = 2-th; lam = 4/T-1
        for P in g:
            for Q in g:
                if P >= Q:
                    z = max(Fr(0), P+Q-T)
                    if 1/P+1/Q-2+lam*z/P < 2*th/T: bad += 1
    need(bad == 0, "Lemma 1 on rational grid")
    need(all(1+(1+(2*th/(2-th)+1)*(w-1))/(2*th/(2-th)) == w*(2+th)/(2*th) for th in g for w in range(1, 9)), "waste cancellation: 1+(1+lam(w-1))/F = w(2+th)/(2th)")
    need(all(d*R(d, t)+Fr(3, 2)*d*(d-1)**(t-1) == T1(d, t) for d in range(1, 60) for t in range(2, 9)), "theta=1 form equals Theorem 1")
    need(all(CCJK(d, t)-T1(d, t) == Fr(d*R(d, t), 2) for d in range(1, 60) for t in range(2, 9)), "Theorem 1 = CCJK22 Prop.13 bound minus (1/2) d R")
    print("== 4. algebra of Theorem 2 (limsup < 3/2)")
    al, be, good = Fr(0), Fr(1), True
    for k in range(1, 41):
        al, be = al+be/2, -be/2
        good &= be == Fr(-1, 2)**k and al == (1-be)/3
        if k >= 1:
            r = 2/be**2
            m2 = 3*(1*Fr(4, 9)+2*Fr(1, 9)); m4 = 3*(1*Fr(16, 81)+2*Fr(1, 81))
            good &= m2 == 2 and r == 2*4**k and m4/be**4 == r*r/6
            good &= (r*r/3)**2*2/(r*(r+1)) > r*r/6       # rank bound contradicts fourth moment
    need(good, "recurrence, rank r=2*4^(t-1), and 2r^3/(9(r+1)) > r^2/6 for t=2..41")

    print("== 5. negative controls")
    n, E = odd4(); non = next((i, j) for i, j in combinations(range(35), 2) if (i, j) not in set(E))
    need(rejects(35, E+[non], 4, 3, "degree"), "NC1 O4 plus one edge rejected (degree 5 > 4)")
    need(rejects(*cyc(8), 2, 3, "far edges") and not pairwise(*cyc(8), 2, 3), "NC2 C8, t=3 rejected (pair at distance 3)")
    need(rejects(4, [(0, 1), (2, 3)], 1, 3, "far edges"), "NC3 two components rejected")
    need(rejects(2, [(0, 0), (0, 1)], 5, 3, "loop"), "NC4 loop rejected")
    need(rejects(2, [(0, 1), (1, 0)], 5, 3, "parallel edge"), "NC5 parallel edge rejected")
    need(rejects(37, E[1:]+[(E[0][0], 35), (35, 36)], 4, 3, "far edges"), "NC6 O4 with an edge replaced by a pendant path rejected")
    need(rejects(35, E, 4, 2, "far edges"), "NC7 O4 rejected at t=2")
    need(70 > T1(4, 3)-1 and 7 > T1(2, 3)-1, "NC8 Theorem 1 lowered by 1 is false (O4, C7)")
    need(not local_ok(*cyc(8), 2, 3), "NC9 proof-step checker fails on the inadmissible C8, t=3")
    need(1/Fr(1)+1/Fr(3, 4)-2+2*Fr(3, 4) < 2, "NC10 Lemma 1 with coefficient 2 in place of 3 is false at P=1,Q=3/4")
    # additional negative controls for sentinel, admissibility, and primality guards
    need(not pairwise(4, [(0, 1), (2, 3)], 1, 10**9 + 1), "NC11 pairwise INF=n+t+1 sentinel rejects disconnected graph at large t")
    need(rejects(4, [(0, 1), (2, 3)], 1, 10**9 + 1, "far edges"), "NC12 oracle rejects same disconnected graph at large t")
    need(not local_ok(6, [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (3, 4)], 4, 2), "NC13 local_ok rejects inadmissible graph (edges 12 and 34 far at t=2)")
    try:
        pg(4); need(False, "NC14 pg(4) should raise Bad (4 is not prime)")
    except Bad as e:
        need(str(e) == "q not prime", "NC14 pg(4) rejected: q not prime (prime-order guard)")

    print("== 6. bounds on h_t(d): CCJK22 Prop.13 -> this work (min of Theorem 1 and edge-ball bound)")
    for t, ds in ((3, range(3, 11)), (4, range(3, 7))):
        for d in ds: print(f"h_{t}({d}) <= {ub(d, t)+1}   (CCJK22 Prop.13 {CCJK(d, t).__floor__()+1}, edge-ball {edgeball(d, t)+1}, 1.5d^t+1: {3*d**t//2+1})")
    need(ub(4, 3)+1 == 71 and ub(5, 3)+1 == 146 and ub(3, 4)+1 == 58, "h_3(4) <= 71, h_3(5) <= 146, h_4(3) <= 58")
    print("RESULT", "ALL PASS" if not FAILS else f"{len(FAILS)} FAILED")
    return 1 if FAILS else 0

if __name__ == "__main__":
    sys.exit(main())
