"""Exact-integer oracle for the Erdos #1157 three-edge and four-edge thresholds.

Python floor: 3.10 (uses `int.bit_count`).  Standard library only; no floating
point and no bare `assert`.  Run with `python3 -I -B`.

Sections, in output order
  1. Seven explicit incidence certificates for s = 3 (also the row-fee
     inequality and the local-rounding bound for each), plus the pointwise
     inequality 5d <= 12 + d*fee(d) for d <= 10000.
  2. For t = 0..1000: the exact local-rounding thresholds b = 7, 8, the
     unrounded global slack at the excluded boundary, the `jump` arithmetic, and
     (t <= 12) the additive constructions.  Also: for these parameters the
     window of arXiv:2410.22607's exact-packing-number theorem is empty.
  3. Eight negative controls (mutated certificates rejected for the expected tag).
  4. Transversal family b = 12m: the arithmetic is checked for m <= 100 and
     q in {0, 1, floor(9m^2/2), 9m^2}; the explicit family(m, q) is only
     constructed and verified for m <= 3.  Nothing here proves the family for all m.
  5. The s = 4 extension (4-edge certificates, t = 0..1000 arithmetic,
     t <= 8 constructions) and three negative controls.
Only (s, q) = (3, 3) and (4, 4) are covered; no general-(s, q) claim is checked.
"""
from fractions import Fraction as F
from itertools import combinations as choose

A = [7,11,19,35,13,21,37,25,41,49,14,22,38,26,42,50,28,44,52,56]
B = [21,37,69,25,41,73,49,81,97,22,38,70,26,42,74,50,82,98,44,76,84,56,15]
C = [23,46,92,113,139,184,197,226,13,26,52,67,104,134,161,208,
     25,35,50,70,100,140,145,200]
T = [7,11,19,35,67,13,21,37,69,25,41,73,49,81,97,14,22,38,70,
     26,42,74,50,82,98,28,44,76,52,84,100,56,88,104,112]
U = [85,170,51,204,15,240,67,131,37,133,25,41,73,137,145,97,161,
     193,22,38,70,134,26,74,82,146,98,194,28,44,52,148,100,164,56,88,152,104]
J = [78,432,149,360,291,216,113,390,170,325,284,195,
     393,54,338,45,228,27,7,73,56,146,448,292]

def check(p, why):
    if not p:
        raise ValueError(why)

def rows(X, b):
    return [sum(1 << j for j, x in enumerate(X) if x >> i & 1)
            for i in range(b)]

def verify(X, b, v, w, u, s=3):
    check(len(X) == v, "length")
    R = rows(X, b)
    check(all(x.bit_count() == w for x in R), "weight")
    check(len(set(R)) == b, "duplicate")
    E = [(1 << v) - 1 - x for x in R]
    for group in choose(E, s):
        z = 0
        for e in group:
            z |= e
        check(z.bit_count() >= v-u, "union")
    if s == 3:
        for i, j, k in choose(range(b), 3):
            m = (1 << i) | (1 << j) | (1 << k)
            count = sum(x & m == m for x in X)
            check(count == (R[i] & R[j] & R[k]).bit_count() <= u, "triple")
        for i in range(b):
            D = [(x % (1 << b)).bit_count() for x in X if x >> i & 1]
            check(sum(fee(d) for d in D) <= budget(b,w,u), "row")
        check(gap(b,v,w,u) <= 0, "bound")

def fee(d):
    return (max(0,d-1)*max(0,d-2)+2)//4

def budget(b,w,u):
    return ((b-1)*(b-2)*u+2*w)//4

def gap(b,v,w,u):
    return b*(5*w-budget(b,w,u))-12*v

for d in range(10001):
    check(5*d <= 12+d*fee(d), "fee")
for X,b,v,w in [(A,6,20,10),(B,7,23,10),(C,8,24,10),
                (T,6,35,15),(T,7,35,15),(U,8,38,15),(J,9,24,10)]:
    verify(X,b,v,w,1)
print("7 incidence certificates OK")

for t in range(1001):
    w, u = 10+15*t, t+1
    a, c = 23+35*t, 24+38*t
    for b,n,slack,margin in [(7,a,1,2),(8,c,0,4)]:
        v = n-1
        check(gap(b,v,w,u) == margin and gap(b,n,w,u) <= 0, "threshold")
        r = b*w-3*v
        check(0 <= r < v, "average")
        check(u*b*(b-1)*(b-2)//6 - (v+3*r) == slack, "global")
    # arXiv:2410.22607: PDN_{s-1}(v,w,u+1) = n needs n*w - u*C(n,s) <= (s-1)v < (n+1)*w - u*C(n+1,s),
    # a nonempty window only if w > u*C(n,s-1); here w < u*C(b,2) for b = 6, 7, 8.
    check(all(w < u*(b*(b-1)//2) for b in (6,7,8)), "window3")
    check(all(w4 < u4*(b*(b-1)*(b-2)//6) for b in (6,7) for w4,u4 in [(6+20*t,t+1)]), "window4")
    check(2*gap(9,c,w,u) == 558+963*t+9*(t%2)-24*c, "nine")
    check((gap(9,c,w,u)>0) == (t>0), "jump")
    if t <= 12:
        verify(A+t*T+[0,0],6,a-1,w,u)
        verify(B+t*T+[0]*(c-1-a),7,c-1,w,u)
        verify(C+t*U,8,c,w,u)
print("t = 0..1000 arithmetic OK, t = 0..12 constructions OK")

def reject(tag, *args):
    try:
        verify(*args)
    except ValueError as e:
        check(str(e) == tag, "wrong rejection")
        return
    raise RuntimeError("accepted " + tag)

for b,X,i,j in [(7,B,0,17),(8,C,8,15)]:
    v = len(X)-1
    Y = [x for h,x in enumerate(X) if h not in (i,j)] + [X[i]|X[j]]
    if b == 8:
        Y[0] += 64
        Y[-1] -= 64
    verify(Y,b,v,10,2)
    verify(Y,b,v,10,1,4)
    reject("union",Y,b,v,10,1)
    Z = X[1:]
    for h in range(b):
        if not (X[0] >> h & 1):
            l = next(l for l,x in enumerate(Z) if x >> h & 1)
            Z[l] -= 1 << h
    verify(Z,b,v,9,1)
    reject("weight",Z,b,v,10,1)
    reject("length",X,b,v,10,1)
    reject("union",X,b,v+1,10,0)
print("8 negative controls rejected for the expected reasons")

def mask(I):
    return sum(1 << i for i in I)

def family(m,q):
    g = 3*m
    R = range(4*g)
    P = {mask(I) for I in choose(R,3)}
    for i in range(0,4*g,3):
        P.remove(7 << i)
    for h in range(q):
        a, c = divmod(h,g)
        for x in range(g):
            I = [x,g+(x+a)%g,2*g+(x+c)%g,3*g+(x-a+c)%g]
            for L in choose(I,3):
                P.remove(mask(L))
            P.add(mask(I))
    return sorted(P)

for m in range(1,101):
    b = 12*m
    for q in sorted({0,1,9*m*m//2,9*m*m}):
        w = (b-1)*(b-2)//2-2*q-1
        n = m*(4*w-q)
        check(gap(b,n,w,1) == 0 < gap(b+1,n,w,1), "equality")
        old = F(3*b*w-b*(b-1)*(b-2)//6,8)
        check(n-old == F(b,24), "saving")
        if m <= 3:
            verify(family(m,q),b,n,w,1)
print("transversal: arithmetic m<=100 (q in {0,1,floor(9m^2/2),9m^2}) OK; explicit constructions m<=3 OK")

# --- 4-edge (s=4) extension: 20v >= b*(6w - L4(b,w,u)) and exact threshold V_7^(4)(t) = 10 + 35t ---
X6_4 = [54, 46, 30, 53, 45, 29, 51, 43, 27]
X7_4 = [31, 103, 43, 75, 51, 45, 86, 92, 116, 120]
T4 = [15, 23, 27, 29, 30, 39, 43, 45, 46, 51, 53, 54, 57, 58, 60,
      71, 75, 77, 78, 83, 85, 86, 89, 90, 92, 99, 101, 102, 105, 106, 108, 113, 114, 116, 120]

def fee4(d):
    return (max(0, d - 1) * max(0, d - 2) * max(0, d - 3) + 12) // 18

def budget4(b, w, u):
    return ((b - 1) * (b - 2) * (b - 3) * u + 12 * w) // 18

def gap4(b, v, w, u):
    return b * (6 * w - budget4(b, w, u)) - 20 * v

for d in range(10001):
    check(6 * d <= 20 + d * fee4(d), "fee4")

for X, b, v, w in [(X6_4, 6, 9, 6), (X7_4, 7, 10, 6), (T4, 6, 35, 20), (T4, 7, 35, 20)]:
    verify(X, b, v, w, 1, s=4)
    for i in range(b):
        D = [(x % (1 << b)).bit_count() for x in X if x >> i & 1]
        check(sum(fee4(d) for d in D) <= budget4(b, w, 1), "row4")
    check(gap4(b, v, w, 1) <= 0, "bound4")

for t in range(1001):
    w, u = 6 + 20 * t, t + 1
    v7 = 10 + 35 * t
    v_below = v7 - 1
    # Local rounding excludes b=7 at v=9+35t (margin 2), while unrounded 4-edge Johnson allows it (slack 2)
    check(gap4(7, v_below, w, u) == 2 and gap4(7, v7, w, u) <= 0, "threshold4_b7")
    r4 = 7 * w - 4 * v_below
    check(0 <= r4 < v_below, "average4")
    check(u * (7 * 6 * 5 * 4 // 24) - (v_below + 4 * r4) == 2, "global4_slack")
    # For t >= 1, b=8 is excluded for v <= 8 + 38*t
    if t >= 1:
        check(gap4(8, 8 + 38 * t, w, u) > 0, "threshold4_b8")
    if t <= 8:
        verify(X6_4 + t * T4, 6, v_below, w, u, s=4)
        verify(X7_4 + t * T4, 7, v7, w, u, s=4)

# 4-edge negative controls
reject("length", X7_4, 7, 9, 6, 1, 4)
reject("union", X7_4, 7, 10, 6, 0, 4)
Z4 = X7_4[1:]
for h in range(7):
    if not (X7_4[0] >> h & 1):
        l = next(l for l, x in enumerate(Z4) if x >> h & 1)
        Z4[l] -= 1 << h
verify(Z4, 7, 9, 5, 1, 4)
reject("weight", Z4, 7, 9, 6, 1, 4)
print("4-edge extension OK: V_7^(4)(t) = 10 + 35t (t = 0..1000 arithmetic, t = 0..8 constructions, 3 negative controls)")
