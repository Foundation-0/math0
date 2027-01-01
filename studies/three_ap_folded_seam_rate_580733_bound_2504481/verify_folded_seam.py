#!/usr/bin/env python3
"""Replay the folded-seam certificate using successive spline primitives."""

import argparse
from bisect import bisect_right
from fractions import Fraction as F
import json
from math import lcm
from pathlib import Path


def check(test, label):
    if not test:
        raise ValueError(label)


q, c = F(1,2), F(2,3)
b, g, j, H = F('1.22'), F('-.163'), F('.12'), F('.234')
a, ap, k = F('-.30'), F('-.25'), F('1.9')
l, h = F('-.014'), F('.006')
r, rate = 2*h-l, F(580733,1000000)
A, B = -g/6, q-b/6
L0, c0 = 1-2*(B-A), 3*q-2*B
cut, x0 = 2*(L0-H+j), c-2*(A+j)-L0
kap = c-x0-c0
beta = (q-kap)/2
lo, J, D, p = F('-.55'), q/(b-g), q/b, (q+2*h)/b

m = lambda x: max(g*x/2, min(b*x/2-q/2, 0))
C = lambda x: min(q+b*x/2, 3*q/2)
L = lambda t: L0-2*(b-g)*t
U = lambda t: (1+L(t))/2
X = lambda t,u: x0+2*b*t+u
E = lambda u: ap+k*u
Y = lambda t,u: 2*(c0-2*b*t-u)-c/2
Z = lambda u: k-a-ap-2*k*u
d = lambda t: (X(t,0)-a)/(k-1)
T = lambda t: (q+g*X(t,0)-b*ap)/(b*k-g)
w = lambda t: (Z(0)-Y(t,0))/(2*k-2)

# Generate a proposed spline by rounded integer iteration.
# The separate rational verification below is authoritative.
N, V = 1200, 10**13
x = sorted({F(i,N) for i in range(int(lo*N),int(p*N)+1)}
           | {p,J,D,(p-c)/b,(c-p)/(2*b)})

def propose():
    y = [c+b*t if t<0 else max(-c/2,c-2*b*t) for t in x]
    z = [2*m(t)-c/2 for t in x]
    scale = lcm(*(t.denominator for t in x+y+z+[c]))
    Xs, ys, zs = [[int(scale*t) for t in row]
                  for row in (x,y,z)]
    v = [V]*len(x)

    def integ(t):
        i = bisect_right(Xs,t)-1
        s = t-Xs[i]
        if i == len(x)-1:
            return S[i]+2*s*V
        return (S[i]+2*s*v[i]
                +s*s*(v[i+1]-v[i])//(Xs[i+1]-Xs[i]))

    for _ in range(180):
        S = [0]
        for i in range(len(x)-1):
            S.append(S[-1]+(Xs[i+1]-Xs[i])*(v[i]+v[i+1]))
        top = 3*integ(int(scale*c))
        v = [((2*integ(u) if t<0 else top-integ(u))-2*integ(z0)
              -8*scale*2500000)*rate.denominator//(8*scale*rate.numerator)
             for t,u,z0 in zip(Xs,ys,zs)]
    return [F(t,V) for t in v]

# Exact first, second and third primitives of the spline.
# There is an upward jump to 1 at the activation point p.
def advance(old,s,y,z):
    f,G,K = old
    return (f+s*(y+z)/2,
            G+s*f+s*s*(2*y+z)/6,
            K+s*G+s*s*f/2+s**3*(3*y+z)/24)

def spline_primitives(knots, ordinates):
    prefix = [(0, 0, 0)]
    for left, right, y, z in zip(knots, knots[1:], ordinates, ordinates[1:]):
        prefix.append(advance(prefix[-1], right - left, y, z))

    def evaluate(t, order=1):
        check(lo <= t <= 1, "primitive domain")
        index = bisect_right(knots, t) - 1
        offset = t - knots[index]
        y = ordinates[index] if t < p else F(1)
        z = y
        if t < p:
            z += offset * (ordinates[index+1] - y) / (knots[index+1] - knots[index])
        return z if order == 0 else advance(prefix[index], offset, y, z)[order-1]

    return evaluate


def R0(P, t):
    return P(c+b*t)/2 if t < 0 else (3*P(c)-P(max(-c/2, c-2*b*t)))/4


def W0(P, t):
    return P(2*m(t)-c/2)/2


def enlarged_terms(P):
    # Each branch is (left,right,const,coefficient,slope,intercept).
    R = [(lo,0,0,q,b,c),
         (0,D,3*P(c)/4,-q/2,-2*b,c),
         (D,1,R0(P, D),0,1,0)]
    W = [(lo,J,0,q,g,-c/2),
         (J,D,0,q,b,-F(5,6)),
         (D,1,W0(P, D),0,1,0)]

    # First and second primitives of R or W.
    def prim(rows,t):
        check(lo <= t <= 1, "outer primitive domain")
        I = G = F(0)
        for u,v0,f,h0,s,y in rows:
            if t<=u:
                break
            e = min(v0,t)-u
            G += I*e+f*e*e/2
            I += f*e
            if h0:
                i0,i1 = s*u+y,s*(u+e)+y
                G += h0*((P(i1,3)-P(i0,3))/s**2-e*P(i0,2)/s)
                I += h0*(P(i1,2)-P(i0,2))/s
        return I,G

    # Mean of the first primitive along an affine argument.
    def avg(rows,f):
        u,v0 = f(l),f(r)
        i,G = prim(rows,u)
        return i if u==v0 else (prim(rows,v0)[1]-G)/(v0-u)

    def K(f):
        return avg(R,f)-avg(W,f)

    xd, xt, xl = [lambda t,F0=F0: X(t,F0(t)) for F0 in (d,T,L)]
    el, et = (lambda t:E(L(t))), (lambda t:E(T(t)))

    def part(rows):
        return (avg(rows,xd)-avg(rows,lambda t:a))/k

    # Integrated low-sheet contribution before the Jacobian factor.
    low = (part(R)+avg(R,xl)-avg(R,xd)
           +(avg(R,el)-avg(R,lambda t:ap))/k
           -2*(part(W)+avg(W,xt)-avg(W,xd)
               +(avg(W,el)-avg(W,et))/k))

    # The high cutoff lies strictly below U throughout the seam.
    sw = K(lambda t:Z(w(t)))
    high = (K(lambda t:Y(t,L(t)))-sw
            +(2*sw-K(lambda t:Z(U(t)))-K(lambda t:Z(cut)))/(2*k))

    def restricted(v0,s):
        y,z = 2*v0-4*s*l-c/2,2*v0-4*s*h-c/2
        return (P(z,2)-P(y,2))/(2*(z-y))

    terms = [
        (P(c+2*l)-P(-c/2+2*l))/2,
        (P(c-4*r)-P(-c/2-4*l))/4,
        (h-l)*(restricted(H,b)-restricted(j,g))/rate,
        (r-l)*(low+high)/(2*rate**2)
    ]

    return terms, (r-l)*low, (r-l)*high


# Exact finite stress test. Read the low digits first.
def finite_test(Q,size,copies,offset):
    scores = {}
    labels = set()

    def digits(n,M):
        for z in range(n,M*Q,M):
            yield z,F(z,M*Q)

    def sq(t):
        return (t+F(1,8))**2

    # Current unread input i is mul*raw + add + beta_i*memory.
    def visit(n,M,left,total,mul=1,add=0,memory=0,
              state=1,forced=None,path=()):
        wt = F(1,256**(size-left))
        big = left>=4 and state>=p and forced is None
        u0,u1 = forced or ((l,3*q/2+h) if big else (m(state),C(state)))

        for z,raw in digits(n,M):
            raw = mul*(raw+(offset if left==size else 0))+add+beta*memory

            if left==1:
                if F('.08') < raw%1 < F('.12'):
                    score = total+wt*sq(raw%1)
                    if M*Q==Q**(size*copies):
                        scores[z]=score
                        labels.update(path)
                    else:
                        visit(z,M*Q,size,score,path=path)
                continue

            t = u0+(raw-u0)%1
            if not u0<t<u1 or t==u0+q:
                continue
            value = total+wt*sq(t)

            if big and t in (q+r,3*q/2+l):
                continue

            if big and q+l<t<q+r:
                s = t-q
                for zz,raw2 in digits(z,M*Q):
                    v = mul*raw2+add+beta*kap*memory
                    u = (c0-2*b*s+2*v-q-beta*(c-4*s))%1
                    e = (2*(v+beta*(c+2*s)-B+2*A+j-b*s)-u)%2

                    check(e in (0,1), "angular sheet")
                    if not 0<u<U(s) or u==L(s) or (e and u>=cut):
                        continue

                    if u<L(s):
                        xx = X(s,u)
                        states = (min(a+k*u,xx),E(u))
                        limits = (max(map(m,states)),C(states[int(e)]))
                        sig,off,parent = 1,0,c+2*s
                    else:
                        xx = Y(s,u)
                        y = min(Z(u),xx)
                        limits = (m(y),C(y))
                        sig,off,parent = -2,q,c-4*s

                    mem = sig*kap**2*memory+kap*parent+xx
                    visit(zz,M*Q*Q,left-2,value+wt*sq(u)/256,
                          sig*mul,sig*add+off,mem,1,limits,
                          path+((int(e),sig),))
                continue

            sig,off,y = ((1,0,2*t-c/2) if t<u0+q
                         else (-2,q,4*c-4*t))
            restrict = big and t>3*q/2+l
            s = t-3*q/2
            limits = (j-2*g*s,H-2*b*s) if restrict else None

            visit(z,M*Q,left-1,value,sig*mul,sig*add+off,
                  sig*kap*memory+y,y,limits,
                  path+(('restricted' if restrict else sig),))

    visit(0,1,size,0)

    # Exhaust all possible proper triples within the accepted set.
    triples = [(i,y,2*y-i) for i in scores for y in scores
               if i<y and 2*y-i in scores]

    check(all(scores[i]+scores[z]>2*scores[y]
              for i,y,z in triples), "finite carry exclusion")

    gap = min(scores[i]+scores[z]-2*scores[y]
              for i,y,z in triples)

    # Select a guaranteed AP-free height bin.
    bins = {}
    for i,f in scores.items():
        bins.setdefault((2*f)//gap,set()).add(i)

    G = max(bins.values(),key=len)
    start = len(G)
    check(all(2*y-i not in G for i in G for y in G if i<y), "finite height bin")

    # Optional finite greedy extension, followed by a fresh AP check.
    for y in sorted(scores,key=scores.get):
        if all(2*y-i not in G and 2*i-y not in G for i in G):
            G.add(y)

    check(all(2*y-i not in G for i in G for y in G if i<y), "finite height bin")
    check({'restricted',(0,1),(0,-2),(1,1),(1,-2)} <= labels, "finite branch coverage")

    return [Q**(size*copies), len(scores), len(triples), start, len(G)]


TERMINAL = F("0.08"), F("0.12")
PARAMETERS = {
    "a": a, "a_prime": ap, "activation": p, "A": A, "b": b, "B": B,
    "beta_1": beta, "c_0": c0, "d_1": -l, "d_2": h, "g": g, "H": H,
    "j": j, "k": k, "kappa": kap, "L_0": L0, "rate": rate, "seam_right": r,
    "sheet_cutoff": cut, "state_min": lo, "state_max": 1,
    "terminal_lo": TERMINAL[0], "terminal_hi": TERMINAL[1], "x_0": x0,
}


def geometry_checks():
    check(p == max((q+2*h)/b, 2*l/g) and g*p/2 <= l and a < ap, "activation")
    check(cut == F(".694") and c-2*(A+j)-L0 == x0, "fold constants")
    for t in (l, r):
        check(0 < d(t) < T(t) < L(t) < q < w(t) < cut < U(t) < 3*q/2, "switch ordering")
        check(X(t,T(t)) < J < E(T(t)) < D and E(L(t)) < 1, "floor switch branch")
        check(lo < Z(U(t)) < Y(t,L(t)) < 1, "upper fold state")
        check(X(t,d(t)) == a+k*d(t) and Y(t,w(t)) == Z(w(t)), "clip intersections")
        check(g*X(t,T(t)) == b*E(T(t))-q, "floor intersection")
        check(2*(B-2*A-j+b*t) == -c0+2*b*t+q+2*beta, "angle lift")
        check(0 < B-2*A-j+b*t < B-2*A-j+b*t+U(t)/2 < F(".6"), "angle range")
        check(-F(".1") < q-B-H+b*t < q-A-j+g*t < F(".4"), "mixed lift")
    for t in (l, h):
        check(A-2*g*t < j-2*g*t < H-2*b*t < B-2*b*t < q, "restricted interval")
        check(lo <= -c/2-4*t <= 1, "restricted state")
    check(2*(q+l)-1 == 2*l and 2*(q+r)-1 < l+q+l
          and 2*(3*q/2+l)-1 <= l+q+l
          and 2*(3*q/2+h)-1 < 2*(q+l), "negative carry classification")
    check(2*r-l < F(1,6) and 2*h-l < F(1,6), "direct endpoint states")
    # Upper representative in the seam midpoint case.
    check(c0-q+2*B == 1, "mixed seam midpoint lift")
    check(2*x0+2*c0-2*c == -2*kap and (q-kap)/2 == beta, "angular shear")


def range_checks():
    extrema = (lo, 0, J, D, 1)
    floor_min = min(m(t) for t in extrema)
    floor_max = max(m(t) for t in extrema)
    cap_min = min(C(t) for t in extrema)
    width = cap_min - floor_max
    check(F("-.0295") <= floor_min and (floor_max, cap_min) == (F(".044825"), F(".1645")),
          "ordinary range extrema")
    check(width > F(1,10) and max(C(t)-m(t) for t in extrema) <= F(3,4),
          "ordinary row widths")
    check(lo <= 2*floor_min-c/2 <= 2*(q+floor_max)-c/2 <= 1, "low state containment")
    check(lo <= 4*c-4*C(1) <= c-4*floor_min <= 1, "high state containment")
    check(lo <= 2*l-c/2 and c+2*l <= 1
          and lo <= 4*c-4*(3*q/2+h) <= c-4*r <= 1, "enlarged state containment")
    for t in (l, r):
        check(lo <= a <= X(t,0) < X(t,L(t)) < 1
              and lo <= ap <= E(L(t)) < 1, "low fold state containment")
    start, end = TERMINAL
    terminal_defect = 2*(end-start)
    check(TERMINAL == (F(2,25), F(3,25)) and terminal_defect == F(2,25)
          and terminal_defect < 1 and floor_max < start < end < cap_min
          and 3*end < q, "terminal row")
    base = [(end-start)*width**(n-1) for n in (1, 2, 3)]
    check(all(value >= rate**n/5000 for n, value in enumerate(base, 1)), "volume base cases")
    return width, terminal_defect, base


def strip_difference(P, floor, cap):
    """Actual row integral minus the row with switch at one half."""
    actual = min(cap, q+floor)
    shifted = min(cap, q)
    if actual == shifted:
        return F(0)
    low = (P(2*actual-c/2)-P(2*shifted-c/2))/2
    high = -(P(4*c-4*shifted)-P(4*c-4*actual))/4
    return low + high


def strip_checks(P):
    check(c-4*m(a) > p, "folded high strip plateau")
    check(m(a) == F(".02445") and m(J) >= F("-.0295"), "low fold floor range")
    check(c+2*m(J) > F(".607") > p and c-4*m(a) > F(".5688") > p,
          "folded strip lower bounds")
    # Each cell is bounded by affine edges. Their vertices certify the
    # floor bounds, even when a phase cap cuts through the shift strip.
    low_bounds = (lambda t: F(0), d, T, L)
    high_bounds = (L, w, lambda t: cut, U)
    rows = 0
    for cell, (lower, upper) in enumerate(zip(low_bounds, low_bounds[1:])):
        for sheet in (0, 1):
            for t in (l, r):
                for u in (lower(t), upper(t)):
                    states = (min(a+k*u, X(t,u)), E(u))
                    floor = max(map(m, states))
                    state = states[sheet]
                    check(a <= min(states) and m(J) <= floor <= m(a), "low strip floor")
                    if state < 0:
                        check(floor >= m(state) > 0 and C(state) < q, "negative strip empty")
                    check(strip_difference(P, floor, C(state)) == 0, "low strip equality")
            rows += 1
    # High-fold rows have an ordinary floor. The wider ordinary floor
    # envelope bounds both integrands throughout their entire shift strips.
    check(c+2*m(J) > p and c-4*m(lo) > p, "ordinary strip plateau")
    for lower, upper in zip(high_bounds, high_bounds[1:]):
        for t in (l, r):
            for u in (lower(t), upper(t)):
                state = min(Y(t,u), Z(u))
                check(m(J) <= m(state) <= m(lo), "high strip floor")
                check(strip_difference(P, m(state), C(state)) == 0, "high strip equality")
        rows += 1
    return rows


def ordinary_certificate(knots, values, P):
    check(len(knots) == 1169 and knots == x and len(values) == len(knots), "interval coverage")
    check(0 < values[0] <= values[-1] <= 1 and
          all(left <= right for left, right in zip(values, values[1:])), "spline order")
    cells = []
    for i, (left, right) in enumerate(zip(knots, knots[1:])):
        middle = (left+right)/2
        margins = []
        for state, value in ((left, values[i]), (right, values[i+1])):
            lower = R0(P, state)
            if left < 0:
                lower = R0(P, middle) + b*P(c+b*middle, 0)*(state-middle)/2
            margins.append(lower-W0(P, state)-rate*value)
        check(min(margins) > F(1,10**7), "ordinary margin")
        cells.append([str(left), str(right), str(values[i]), str(values[i+1]), *map(str, margins)])
    return cells


def log_bounds(t):
    z = (t-1)/(t+1)
    lower = sum(2*z**i/i for i in range(1,40,2))
    return lower, lower+2*z**41/(41*(1-z*z))


def log_certificate():
    benchmark = F(3629,6250)
    check(rate-benchmark == F(93,10**6), "rate gain")
    bounds = [["2.50484990840", "2.50484990842"], ["2.50448090869", "2.50448090870"]]
    b1, b2 = log_bounds(F(2))
    for candidate, (low, high) in zip((benchmark, rate), bounds):
        a1, a2 = log_bounds(1/candidate)
        check(F(low)**2*b2 < 8*a1 and 8*a2 < F(high)**2*b1, "logarithm enclosure")
    numerator, denominator, bound = 33443, 42654, F("2.504481")
    check(rate.denominator**denominator < (rate.numerator**denominator << numerator),
          "integer power inequality")
    check(8*F(numerator, denominator) < bound**2, "strict exponent comparison")
    return {"benchmark": str(benchmark), "enclosures": bounds,
            "power": [numerator, denominator], "upper_bound": str(bound)}


def read_data(root):
    def reject(token):
        raise ValueError(f"inexact numeric token {token}")

    return json.loads((root/"CERTIFICATES.json").read_bytes(),
                      parse_float=reject, parse_constant=reject)


def run(root, emit, probe):
    if probe == "geometry":
        geometry_checks()
        return "geometry"
    if probe == "ranges":
        width, defect, bases = range_checks()
        return [str(width), str(defect), *map(str, bases)]
    if probe == "log":
        return log_certificate()
    if probe == "finite":
        return finite_test(19,4,1,F(1,60))
    data = None if emit else read_data(root)
    if emit:
        knots, values = x, propose()
    else:
        intervals = data["intervals"]
        knots = [F(row[0]) for row in intervals]+[F(intervals[-1][1])]
        values = [F(row[2]) for row in intervals]+[F(intervals[-1][3])]
    check(knots == x and len(values) == 1169, "interval coverage")
    P = spline_primitives(knots, values)
    if probe == "strip":
        check(strip_checks(P) == data["strip_rows"], "strip coverage")
        return "strip"
    if probe == "ordinary":
        check(ordinary_certificate(knots, values, P) == data["intervals"], "ordinary claims")
        return "ordinary"
    terms, low, high = enlarged_terms(P)
    surplus = sum(terms)-rate
    check(surplus > F(1,10**6), "enlarged margin")
    enlarged = {"terms": list(map(str, terms)), "low_unweighted": str(low),
                "high_weighted": str(high), "margin": str(surplus)}
    if probe == "enlarged":
        check(enlarged == data["enlarged"], "enlarged claims")
        return "enlarged"
    geometry_checks()
    width, defect, bases = range_checks()
    rows = strip_checks(P)
    logarithm = log_certificate()
    intervals = ordinary_certificate(knots, values, P)
    finite = [finite_test(19,4,1,F(1,60)), finite_test(7,4,2,F(1,16))]
    result = {
        "base_volumes": list(map(str, bases)), "enlarged": enlarged, "finite": finite,
        "intervals": intervals, "logarithm": logarithm, "ordinary_width_lower": str(width),
        "parameters": {key: str(value) for key, value in PARAMETERS.items()},
        "strip_rows": rows, "terminal_defect_bound": str(defect),
    }
    if not emit:
        check(result == data, "certificate claims")
        return {
            "cells": len(intervals), "finite": finite, "rate": str(rate), "strip_rows": rows,
            "ordinary_margin_floor_1e12": min(F(t) for row in intervals for t in row[4:])*10**12//1,
            "enlarged_margin_floor_1e12": surplus*10**12//1,
        }
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parent)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--emit", action="store_true")
    mode.add_argument("--probe", choices=("geometry", "ranges", "log", "finite",
                                          "strip", "ordinary", "enlarged"))
    args = parser.parse_args()
    try:
        result = run(args.root, args.emit, args.probe)
    except ValueError as error:
        if args.probe:
            print(json.dumps({"rejected": str(error)}, sort_keys=True, separators=(",", ":")))
            return 42
        raise
    print(json.dumps(result, sort_keys=True, indent=2 if args.emit else None,
                     separators=None if args.emit else (",", ":")))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
