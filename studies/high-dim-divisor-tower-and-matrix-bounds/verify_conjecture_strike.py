"""Rational certificates for the two bounds in matrix_bounds.md. Standard library only."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial, isqrt

SCALE = 10**18


def require(condition, detail):
    if not condition:
        raise ArithmeticError(detail)


def down(x):
    return Q((x * SCALE) // 1, SCALE)


def upper_sqrt(x):
    n = isqrt(x.numerator * SCALE**2 // x.denominator)
    return Q(n + 1, SCALE)


def small_log(x):
    # 1 <= x <= 2. Sum 22 odd powers of z, then majorise by a geometric series.
    require(1 <= x <= 2, ("range reduction", x))
    z = (x - 1) / (x + 1)
    t = z
    total = Q(0)
    for n in range(1, 45, 2):
        total += 2 * t / n
        t *= z * z
    return down(total), down(total + 2*t/(45*(1-z*z))) + Q(1, SCALE)


LOG_TWO = small_log(Q(2))


def log_interval(x):
    require(isinstance(x, Q) and x >= 1, ("log domain", x))
    m = x.numerator.bit_length() - x.denominator.bit_length()
    m -= int(x < 2**m)
    low, high = small_log(x / (2**m))
    return low + m*LOG_TWO[0], high + m*LOG_TWO[1]


def triples():
    # Normalise the first row and column. Each coordinate gives one step
    # on (Z/3)^4 for the exponents in the remaining 2 by 2 block.
    steps = Counter()
    for x, a, b, y, c, d in product((0, 1), repeat=6):
        steps[tuple((s-x)*(t-y) % 3 for s in (a,b) for t in (c,d))] += 1
    distribution = {(0, 0, 0, 0): 1}
    result = {}
    for k in range(1, 16):
        updated = Counter()
        for state, count in distribution.items():
            for jump, weight in steps.items():
                updated[tuple((a+b) % 3 for a,b in zip(state, jump))] += count*weight
        distribution = updated
        require(sum(updated.values()) == 64**k, ("triple mass", k))
        good = 0
        for (a,b,c,d), count in distribution.items():
            # 1, alpha, alpha^2 in the basis (1, alpha) have masks 1, 2, 3.
            det = 0
            for power in (a+d, b+c, a, b, c, d):
                det ^= (1,2,3)[power % 3]
            if det:
                good += count
        result[k] = Q(good, 64**k)
    require(result[1] == 0 and result[2] == Q(9,64), "3-minor calibration")
    return result


P3 = triples()


def minor_probability(k, j):
    if j <= 1:
        return Q(1)
    if j == 2:
        return Q(2,3) * (1 - Q(5,8)**k)
    if j == 3:
        return P3[k]
    # Expected chi square after a uniform common phase, by Fourier support.
    chi = Q(0)
    for h in range(2, j+1):
        count, rem = divmod(2**h + 2*(-1)**h, 3)
        require(rem == 0, ("character count", h))
        chi += comb(j,h) * count * Q(2**h+1, 2**(h+1))**k
    prob = Q(1)
    for c in range(1, j):
        a = Q(1, 3**c)
        prob *= max(Q(0), 1-a-upper_sqrt(chi*a*(1-a)))
    return down(prob)


def surplus(k, B):
    n = 2**k
    total = sum(minor_probability(k,j) * Q(n*n, B)**j / factorial(j)**2
                for j in range(1, min(n, 12)+1)) + 1
    return log_interval(total)[0]/n - log_interval(Q(B+1, B))[1]


# d, k, B, a and an interior point where the derivative is negative.
CERTIFICATES = (
    (2,3,25,".23",4), (2,4,59,".14",6), (2,5,150,".08",10),
    (2,6,411,".046",16), (2,7,1192,".026",30), (2,8,3452,".015",50),
    (2,9,9405,".009",80), (2,10,26211,".0053",140),
    (2,11,81301,".003",220), (2,12,264781,".00165",400),
    (2,13,905319,".0009",850), (2,14,3204818,".00047",1500),
    (2,15,11418134,".000245",3000),
    (3,6,170,".29",6), (3,7,404,".21",8), (3,8,953,".15",12),
    (3,9,2258,".105",16), (3,10,6341,".07",22),
    (4,6,116,".8",4), (4,7,241,".6",5), (4,8,552,".45",6),
    (5,7,180,"1.24",3), (6,7,150,"2.1",3),
    (7,7,132,"3.2","2.5"), (8,7,121,"4.47","2.2"),
)


def scalar_certificate(d, k, B, a, start):
    u = Q(d, B+1)
    require(a > u and a > Q(d*d*B, (B+1)**2), ("tangent", d,k))

    def derivative(y):
        return (a*y-a+u)*(B+y**d) - d*y**d

    lo, hi = start, Q(10000)
    require(1 < lo < hi and derivative(lo) < 0 < derivative(hi), ("roots",d,k))
    for _ in range(40):
        mid = (lo+hi)/2
        if derivative(mid) < 0:
            lo = mid
        else:
            hi = mid
    require(derivative(lo) < 0 <= derivative(hi), "bracket lost")
    value = a*(lo-1) - (a-u)*log_interval(hi)[1] - log_interval((B+hi**d)/(B+1))[1]
    require(value > 0, ("second minimum", d,k,value))
    return down(1 + surplus(k,B)/a)


def uniform(k, B):
    # Kearns-Saul for x >= 0, exponential remainder for x < 0.
    log_b = log_interval(Q(B))[0]
    c = Q(B-1, 2*(B+1))/log_b
    require(c >= Q(1,B+1), ("negative half", k))
    gain = down(surplus(k,B)/c)
    depth = 5 if k == 6 else 3
    require(gain > 0 and (1+gain/depth**2)**(4*depth**2) > 2**k, ("all depths", k))
    if k <= 2:
        require((1+gain/4)**10 > 2**k, ("nuclear small", k))
    return gain


def main():
    for k,B in enumerate((4,4,4,9,22,43),1):
        gain = uniform(k,B)
        print(f"k={k} uniform d^2 times excess per row >= {gain}")
    passed = set()
    for d,k,B,a,start in CERTIFICATES:
        ratio = scalar_certificate(d,k,B,Q(a),Q(start))
        power = 10 if d == 2 else 4*d*d
        require(ratio > 1 and ratio**power > 2**k, ("final comparison",d,k,ratio))
        if k in (15,10,8,7) and (d,k) in ((2,15),(3,10),(4,8),(8,7)):
            print(f"d={d} k={k} power sum per row >= {ratio}")
        passed.add((d,k))
    wanted = {(2,k) for k in range(3,16)} | {(3,k) for k in range(6,11)}
    wanted |= {(4,k) for k in range(6,9)} | {(d,7) for d in range(5,9)}
    require(passed == wanted and len(passed) == len(CERTIFICATES), "missing case")
    print("PASS nuclear k=1..15, all d>=3 k=1..6, k=7 d=3..8, k=8 d=3..4, k=9..10 d=3")


if __name__ == "__main__":
    main()
