"""Count subsets within columns. Run from any directory."""
from collections import Counter
from itertools import combinations, product
from math import comb as C
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT.joinpath("data")


def need(ok, reason):
    if not ok:
        raise ValueError(reason)


def numbers(name):
    return [int(v) for v in DATA.joinpath(name+".txt").read_text().split()]


def check(w, m, s, cap, n, total, exact=False):
    need(len(w) == n and sum(b.bit_count() for b in w) == total, "shape or weight")
    counts = Counter()
    for b in w:
        need(0 <= b < 1 << m, "mask")
        counts.update(combinations([i for i in range(m) if b & (1 << i)], s))
    need(max(counts.values(), default=0) <= cap, "overflow")
    if exact:
        need(len(set(w)) == n and len(counts) == C(m, s), "incomplete design")
        need(set(counts.values()) == {cap}, "wrong index")


def design(w, m, s, k, l, n):
    need(all(x.bit_count() == k for x in w), "size")
    check(w, m, s, l, n, k*n, True)


def rows(name):
    d = {}
    for line in DATA.joinpath(name).read_text().splitlines():
        a, b, *w = map(int, line.split())
        need((a, b) not in d, "duplicate key")
        d[a, b] = w
    return d


def designs():
    for name, v, t, k, l, b in [
        ("sqs8", 8, 3, 4, 1, 14), ("sqs16", 16, 3, 4, 1, 140),
        ("quad", 10, 3, 4, 1, 30), ("pent", 10, 3, 5, 3, 36),
        ("witt", 12, 5, 6, 1, 132), ("derived", 11, 4, 5, 1, 66),
        ("octads", 24, 5, 8, 1, 759), ("biplane", 16, 2, 6, 2, 16),
        ("three", 10, 3, 4, 3, 90)
    ]:
        design(numbers(name), v, t, k, l, b)
    need(all((x & y).bit_count() == 2 for x, y in combinations(numbers("biplane"), 2)), "flat")
    need([b >> 1 for b in numbers("witt") if b & 1] == numbers("derived"), "derivation")
    all4 = {n for n in range(1024) if n.bit_count() == 4}
    for l in range(1, 8):
        sub = numbers("three")[:30*min(l, 7-l)]
        design(sub if l < 4 else list(all4.difference(sub)), 10, 3, 4, l, 30*l)
    for name, cap, n, e in [("early", 1, 25, 100), ("endpoint", 3, 37, 182), ("seed", 4, 52, 252), ("secondSeed", 5, 64, 311)]:
        check(numbers(name), 10, 3, cap, n, e)
    check(numbers("quad")[:28], 10, 3, 1, 28, 112)
    source = ROOT.joinpath("lean","Defect","Blocks.lean").read_text()
    matches = re.findall(r"def (\w+) : L := \[([^\]]+)\]", source)
    need(len(matches) == 9, "Lean block table")
    for name, values in matches:
        need([int(v) for v in values.split(",")] == numbers(name), name)


def bounds():
    # Ordered weights in the proof, plus the bounds from the two row partitions.
    for k in range(257):
        need(70*k <= 260 + 5*C(k, 3) + 4*C(k, 2)*(max(k-2, 0)//3), "support")
        if k <= 10:
            need(36*k + 24*(k == 6) <= 120+6*C(k, 3), "six")
            need(36*k + 18*(k not in (4, 5)) <= 120+6*C(k, 3), "exception")
            d = max(0, k-1)
            adj = 21 if d == 5 else 3*(d*max(0, d-1)//3)
            need(adj % 3 == 0 and adj <= 2*C(d, 2)+(k == 6), "point")
            for mult, slope, base, a, b in [(1,440,1640,5,13),(2,268,940,2,7)]:
                need(slope*k <= base+a*k*adj+2*b*C(k,2)*(mult*max(k-2,0)//3), "end")
        if k <= 12:
            need(35*(k-6) <= C(k,4)*(max(0,k-4)//3), "Witt")
    for k in range(6, 11):
        b = 10-k
        need(2*k+k*C(b,2)+C(b,3) <= 52, "large")
    for i, j in product(range(3), range(6)):
        if j <= 4:
            need(2*(i+j-3) <= i*C(j,2)+C(j,3), "mixed")
        if i or j <= 3:
            z = i*C(j,2)+C(i,2)*(j//2)
            need(3*(i+j-3) <= z and 13*(i+j) <= 43+3*z+C(j,3), "outside")
        if j <= 2:
            for k in (0,1):
                val = 2*C(j,2)*(i//2)+i*j*k
                need(2*(i+j-3+k) <= val and 4*(i+j+k) <= 14+val, "two pivots")
    for c in (78,83,88,93):
        n = 132-c
        p = 6*n+2*c//5-1
        need(7*c <= 660 and c%5 == 3 and p-6*n-28 == 2*(1+(c-78)//5), "Witt gap")
        need(p-6*n-19 >= 11, "complement")
    need(12*((11*(10//3))//4)//5 == 19 and 3*4-3 > 8, "packing")
    need(8//3 == 2 and 8+2*2+6 <= 19, "large pivot")
    for r in range(2, 41):
        m = 4**r
        p = C(m,2)
        t = C(m,3)//4
        c = 3*((3*t-10)//15)+2
        n = t-c
        pred = 4*n+2*c//3-1
        ub = (260*n+5*C(m,3)+4*p*((m-2)//3))//70
        D = 10*n-4*t
        need(0 <= D < 30 and D%6 == 4, "last")
        need(210*(pred-ub) >= 8*p-8*D-280 > 8*p-520, "quadratic")
        need(128*(pred-ub) >= m*m, "growth")
        if m in (16,64):
            need((pred,ub) == {16:(282,279),64:(20836,20761)}[m], "sample")
        if r >= 4:
            switches = 32*((p-D)//8960)
            x, y = p//6-20*switches, 16*switches
            rem = 4*t-4*x-20*y
            need(rem%10 == 0 and (C(m-1,2)-m+1)%6 == 0, "divisibility")
            need(switches <= m*m//256 and (m-4)%3 == (m-10)%3 == 0, "directions")
            size = x+y+rem//10
            e = 4*x+6*y+5*(rem//10)
            need(0 <= size-n < 896 and 0 <= ub-e+6*(size-n) <= 3000, "rounding loss")
    for s in range(5, 22, 2):
        for v in [s+1+3*factorial(s+1)*i for i in (1,2,3)]:
            need(all(C(v-j,s-j)%(s+1-j) == 0 for j in range(s)), "admissible")
            need((v-s+1)%3 == 2, "local remainder")
        for k in range(s+1,s+100):
            need(C(s+2,3)*(k-s-1) <= C(k,s-1), "higher support")


def factorial(n):
    return C(n,1)*factorial(n-1) if n else 1


def second():
    for k in range(11):
        d = max(0,k-1)
        price = {3:2,4:6}.get(d,0)
        need(k > 5 or 22*k <= 80+k*price, "point price")
        need(k < 7 or 36*k+49 <= 120+6*C(k,3), "budget")
        need(18*k+(k not in (4,5)) <= 60+3*k*(C(d,2)//3), "pivot")
    for l in range(2,30,3):
        for x in range(12*l+1):
            y = min((12*l-x)//2,(9*(16*l//3)-3*x)//8)
            need(2*x+6*y <= 36*l-6, "link bound")
        need((60*l+12)*22 > 80*(12*l+4)+10*(36*l-6), "price total")
        need(9*12 < 2*(90-30), "pairs outside")

    for a, d in product(range(20), range(26)):
        if (2*a+d)%3 == 1:
            need(a+2*d >= 2, "pair cut")
    for a, d in product(range(33), range(9)):
        if (3*a+d)%6 == 0 and 3*a+4*d >= 18:
            need(a+d >= 6, "row cut")
    for u, z in product(range(3), repeat=2):
        slack = 8-3*u-4*z
        if slack < 0:
            continue
        x = 8-2*u+z
        if u:
            need(6*x+2*(3*slack+3*u+15*z) < 90, "short column")
        elif z == 2:
            need(slack == 0 and all(j%3 for j in (1,2)), "six congruence")
        elif z == 1:
            need(3*slack == 2*6 and 6*x < 2*(45-15), "outside six")
        else:
            need(4*x+3*slack < 60, "rows")


def sweep():
    seeds, lower = rows("bases.txt"), rows("lower.txt")
    for (l,q),w in seeds.items():
        n = 30*l-3*q-2
        check(w,10,3,l,n,4*n+2*q)
    lines = DATA.joinpath("grid.tsv").read_text().splitlines()[1:]
    need(len(lines) == 216, "grid length")
    statuses = Counter()
    seen = set()
    for line in lines:
        l,c,n,p,s,lo,hi = line.split()
        l,c,n,p,lo,hi = map(int,(l,c,n,p,lo,hi))
        q = c//3
        need(1 <= l <= 8 and 0 <= q < 6*l and c == 3*q+2 and n == 30*l-c, "range")
        need(p == 4*n+2*q and lo <= hi <= p and (l,q) not in seen, "interval")
        seen.add((l,q))
        if s == "exact":
            w = None
            for (k,b),base in seeds.items():
                j,r = divmod(q-b,18)
                i = l-k-3*j
                if r == 0 and min(i,j) >= 0:
                    w = base+numbers("quad")*i+numbers("pent")*j
                    break
            need(w is not None and lo == hi == p, "construction")
        else:
            w = lower.pop((l,q))
            bound = p
            if l == 1:
                bound = min(bound, max(4*n, min(3*n+25, max(3*n+23,(86*n+484)//26,(7*n+28)//2))))
            if q == 6*l-1 and l%3:
                j = 1 if l%3 == 1 else 2
                a,b,f,g = (5,13,440,1640) if j == 1 else (2,7,268,940)
                need(g*n+a*720*l+b*90*(8*j*l//3) < f*p, "strict end")
                bound = min(bound,p-1)
            if q == 6*l-2 and l%3 == 2:
                bound = min(bound,p-1)
            need(hi == bound and s == ("open" if hi == p else "failure"), "status")
        check(w,10,3,l,n,lo)
        statuses[s] += 1
    need(not lower and statuses == Counter(exact=202,failure=13,open=1), "coverage")


def reject():
    for name,m,s,k,n in [("witt",12,5,6,132),("sqs16",16,3,4,140),("quad",10,3,4,30)]:
        a = numbers(name)
        for w in [a[:-1],a[:-1]+[a[0]],a[:-1]+[a[-1] << m]]:
            try:
                design(w,m,s,k,1,n)
            except ValueError:
                continue
            raise RuntimeError("tamper accepted")
    try:
        check(numbers("early"),10,3,1,25,101)
    except ValueError:
        return
    raise RuntimeError("score accepted")


if __name__ == "__main__":
    designs()
    bounds()
    second()
    sweep()
    reject()
    print("subsets OK. 216 cases, 792 five-sets, 42504 octad tests, 10 mutations rejected")
