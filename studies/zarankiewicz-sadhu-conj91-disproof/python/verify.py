from itertools import combinations
from collections import Counter
from math import comb

def require(ok, msg):
    if not ok:
        raise ValueError(msg)

V = range(10)
triples = list(combinations(V, 3))

def check(cols, n, ones, hist, uniform=None):
    require(len(cols) == n, "column count")
    require(all(type(b) is int and 0 <= b < 1024 for b in cols), "mask")
    if uniform is not None:
        require(len(set(cols)) == n, "duplicate block")
        require(all(b.bit_count() == uniform for b in cols), "block size")
    # Transpose into ten sets of column indices. Preserve repeated columns.
    rows = [{j for j, b in enumerate(cols) if (b >> i) & 1} for i in V]
    require(sum(map(len, rows)) == ones, "number of ones")
    counts = Counter(len(rows[i] & rows[j] & rows[k]) for i,j,k in triples)
    require(counts == hist, counts)

seed = [15,15,464,720,960,828,47,199,775,91,203,307,659,
   787,355,675,157,781,117,341,405,661,613,613,421,569,
   569,345,425,425,713,841,241,961,62,782,182,310,598,
   598,678,454,454,602,410,410,362,618,682,906,242,866,
   348,668,236,364,716,932,248,880,944]

small = [43,481,364,625,404,614,55,199,676,712,250,93,852,
   180,824,653,773,930,293,398,338,659,542,409,843]

check(seed, 61, 301, {4:10, 5:110})
check(small, 25, 119, {1:18,2:102})

def rotate(b):
    return (b & 512) | ((b << 1) & 511) | ((b >> 8) & 1)

extra = []
for b in (47,107,541,595):
    for _ in range(9):
        extra.append(b)
        b = rotate(b)

check(extra, 36, 180, {3:120}, 5)
check(seed + extra, 97, 481, {7:10, 8:110})

def mask(S):
    return sum(1 << i for i in S)

# Two disjoint quadruple systems on the affine plane plus infinity.
Q = []
for x,y in ((0,1),(1,0),(1,1),(1,2)):
    for c in range(3):
        Q.append([9] + [i for i in range(9)
                        if (x*(i//3)+y*(i%3))%3 == c])

for a in range(9):
    for r in (1,2):
        Q.append([i for i in range(9)
                  if ((i//3-a//3)**2 + (i%3-a%3)**2)%3 == r])

p = [0,1,2,3,5,6,7,9,8,4]
first = list(map(mask, Q))
second = [mask(p[i] for i in B) for B in Q]

for d in (first,second):
    check(d, 30, 120, {1:120}, 4)

two = first + second
five = sorted(set(map(mask, combinations(V,4))) - set(two))

check(two, 60, 240, {2:120}, 4)
check(five, 150, 600, {5:120}, 4)

def check_relaxation(lam, profile):
    # Davies, Gill and Horsley, Theorem 1.2.
    for v in (1, 2):
        cap = lam * comb(10-v, 3-v)
        for k in range(3, 11):
            u = comb(k-v, 3-v)
            a = cap % u
            lhs = 0
            for i, x in profile.items():
                w = comb(i-v, 3-v) - a if i < k else u-a
                lhs += x * comb(i, v) * w
            rhs = comb(10, v) * (cap // u) * (u-a)
            require(lhs <= rhs, ("DGH", v, k, lhs, rhs))

def audit(q):
    lam, n = 2+3*q, 25+36*q
    T, rem = divmod(lam*comb(10,3), 4)
    c = T-n

    require(rem == 0 and 1 <= c and 5*c <= 3*T and c%3 == 2,
            "range")

    mu = lam*comb(9,2)%3
    sig = 4*(c%3) - 6*(2*(c%3)//3)

    require(1 <= sig < 3 and 10*mu != 3*sig, "Theorem B(7)")

    # Roman with k >= 11 has second term >= 8n.
    rom = min(
        (3*120*lam + 2*(k+1)*n*comb(k,2)) // (3*comb(k,2))
        for k in range(2,11)
    )
    require(rom == 123+180*q and 8*n > rom, "Roman")
    target = rom-1

    # Pair budget. A k-block costs k-2 units and earns w[k] points.
    w = [0,0,0,0,1,2,2,2,2,2,2]
    dp = [0]
    for t in range(1,8*lam+1):
        dp.append(max(dp[t-k+2]+w[k]
                      for k in range(3,min(10,t+2)+1)))

    cap = 120*lam + 45*dp[-1]
    gaps = [comb(k,3)+comb(k,2)*w[k] - (20*k-70)
            for k in range(11)]

    require(min(gaps) == 0 and
            [i for i,g in enumerate(gaps) if not g] == [4,5,6],
            "supporting inequality")

    require(cap == 20*target-70*n, "upper bound")

    # Equality forces triple saturation and column sizes 4,5,6.
    profiles = []
    for z in range(n+1):
        y = target-4*n-2*z
        x = n-y-z
        if min(x,y) >= 0 and 4*x+10*y+20*z == 120*lam:
            profiles.append((x,y,z))

    require(profiles == [(5,18+36*q,2)], profiles)
    x,y,z = profiles[0]

    check_relaxation(lam, {4:x,5:y,6:z})

    # Every row on a six must have a feasible saturated link.
    possible = any(
        3*i+6*j+10*h == 36*lam
        for i in range(x+1)
        for j in range(y+1)
        for h in range(1,z+1)
    )

    require(z > 0 and not possible, "row obstruction")
    print(n, lam+1, rom, target, target-1)

audit(0)
audit(1)
audit(2)

def double(D,v):
    # Round-robin matchings on v-1 residues plus the last point.
    m = v-1
    F = [[(i,m)] + [((i+k)%m,(i-k)%m) for k in range(1,v//2)]
         for i in range(m)]
    return (D + [tuple(x+v for x in B) for B in D] +
            [(a,b,c+v,d+v) for i in range(m) for a,b in F[i]
             for s in (0,1) for c,d in F[(i+s)%m]])

D = [tuple(i for i in V if b >> i & 1) for b in two]
D = double(double(D,10),20)

require(len(D) == len(set(map(mask,D))) == 4940, "simple")

C = Counter(t for B in D for t in combinations(sorted(B),3))
require(C == Counter({t:2 for t in combinations(range(40),3)}),
        "design 40")

w40 = [0]*4 + [1] + [2]*36
require(all(comb(k,3)+comb(k,2)*w40[k] >= 20*k-70
            for k in range(41)), "40 inequality")

require((70*1977+2*comb(40,3)+comb(40,2)*(152//3))//20 == 9857,
        "40 bound")

print("verified")
