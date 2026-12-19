"""Independent exact prime-power gap exclusion for N=4, k>=201.

This verifier takes the analytic inequalities and necessary harmonic congruences
in the accompanying proof as hypotheses. Arithmetic uses only integers and
reduced fractions. No outside data files or modules are needed.
"""
from fractions import Fraction as Q
from functools import cache
from math import comb, floor, prod

HEIGHT = 55
CUTOFF = 76
# log 4 = 4 arctanh(1/3). The remaining terms are bounded by a geometric series.
LOW = sum(Q(4, (2*i+1)*3**(2*i+1)) for i in range(256))
HIGH = LOW + Q(5,3**513)


def check(flag, detail):
    if not flag:
        raise ArithmeticError(detail)


def parameters(p):
    w = {2:Q(4), 3:Q(1,3)}.get(p, Q(1))
    # g>1/16 implies j>=-3. a>=1 gives w^2*g<81.
    j = -3
    while w*w*Q(p)**j < 81:
        g = Q(p)**j
        if g > Q(1,16):
            a = 1
            while a*a*w*w*g < 81:
                # T<k<=pT, so 2 < a*w*g < 9*p/4.
                if 2 < a*w*g < Q(9*p,4):
                    yield j,g,a,w
                a += 1
        j += 1


def exact_search(k, d, anchor):
    # n+i=anchor for 1<=i<=k. F_k(n+d)/F_k(n) is strictly decreasing in n.
    lo, hi = max(0, anchor-k), anchor-1
    check(d >= k, "invalid gap")
    while lo <= hi:
        n = (lo+hi)//2
        diff = prod(range(n+d+1, n+d+k+1)) - 4*prod(range(n+1, n+k+1))
        check(diff != 0, ("actual witness", k, d, n))
        if diff > 0:
            lo = n+1
        else:
            hi = n-1


def small(p, j, g, a, w):
    for ell in range(CUTOFF):
        T = p**ell
        if p*T < 201 or j+2*ell < 1:
            continue
        d = g*T*T
        v = a*w*g*T
        anchor = d*(1+v)/3
        if anchor.denominator != 1:
            continue
        z = v/3+Q(5,6)
        L, U = LOW*z, HIGH*z
        # |k-log(4)*z|<100/k<1, so this interval covers all possible k.
        for k in range(floor(L), floor(U)+2):
            if k < 201 or not T < k <= p*T:
                continue
            if not 2*k < v < Q(9*k,4) or 16*d <= k*k:
                continue
            if k*(k-U) >= 100 or k*(L-k) >= 100:
                continue
            check(d.denominator == 1, "nonintegral d")
            exact_search(k, int(d), int(anchor))
            yield p, j, a, ell, k


def harmonic_evaluator(p):
    # (p*b+r)^(-1) = sum_{i<H} (-p)^i r^(-i-1) b^i mod p^H.
    M = p**HEIGHT
    inverses = [pow(r,-1,M) for r in range(1,p)]
    coeffs = [(-p)**i * sum(pow(v,i+1,M) for v in inverses) % M
              for i in range(HEIGHT)]
    pascal = [[comb(i+1,j) for j in range(i)] for i in range(HEIGHT)]

    @cache
    def unit_prefix(B):
        # sum_{b<B} ((b+1)^(i+1)-b^(i+1))=B^(i+1).
        # Solve this triangular system over Z before any modular reduction.
        sums = []
        for i,row in enumerate(pascal):
            rhs = B**(i+1)-sum(c*s for c,s in zip(row,sums))
            val, remainder = divmod(rhs,i+1)
            check(remainder == 0, "power sums")
            sums.append(val)
        pref = [sum(c*(s % M) for c,s in zip(coeffs,sums)) % M]
        for r in range(1,p):
            pref.append((pref[-1]+pow(p*B+r,-1,M)) % M)
        return tuple(pref)

    @cache
    def harmonic(h, n):
        # Return p^(h-1) * H_n mod M for 0<=n<p^h, with empty base case.
        if h == 0:
            check(n == 0, "out of range")
            return 0
        B, r = divmod(n,p)
        return (harmonic(h-1,B)+p**(h-1)*unit_prefix(B)[r]) % M

    return harmonic


def direct_checks(p, harmonic):
    # Independent direct summation strips p powers term by term.
    M = p**HEIGHT
    h = 1
    nmax = p*(HEIGHT+5)+1
    while p**h <= nmax:
        h += 1
    total = wrong = verified = 0
    for n in range(1,nmax+1):
        scale, v = p**(h-1), n
        while v % p == 0:
            scale //= p
            v //= p
        total = (total+scale*pow(v,-1,M)) % M
        if n % p in {0,1,p-1} or n < p:
            actual = harmonic(h,n)
            check(total == actual, ("harmonic",p,h,n))
            verified += 1
            if n == p or n == p*(HEIGHT+5):
                # A perturbation in the most significant retained digit
                # must be detected even though all lower digits agree.
                check((total+p**(HEIGHT-1)) % M != actual, "undetected mutation")
                wrong += 1
    return verified, wrong


def height(p, j, g, a, w, harmonic):
    L, U = LOW*a*w*g/3, HIGH*a*w*g/3
    # Both k/T and (k-1)/T differ from K by less than 3/T.
    lo, hi = L-Q(3,p**CUTOFF), U+Q(3,p**CUTOFF)
    if hi <= 1 or lo > p:
        return 0
    # For p != 3, p^(ell+j) mod 3 is periodic with period dividing 2.
    if p != 3 and all((1+a*int(w)*pow(p,ell+j,3)) % 3 for ell in (76,77)):
        return -2
    if (p,j,a) in {(11,1,2), (3,-1,40)}:
        # g = d/T^2 > 11(k/T)^2/100 at k>=10^9.
        check(p**CUTOFF >= 10**9 and lo > 0 and 100*g <= 11*lo**2,
              "asymptotic lower bound insufficient")
        return -1
    goal = 3*a*w/4
    nodes = {(0,0)}
    for h in range(1,HEIGHT+1):
        scale = p**(h-1)
        mod = p**h
        # Sum of the two floors equals floor((k-1)*scale/T) or one less.
        sums = range(floor(lo*scale)-1, floor(hi*scale)+1)
        nxt = set()
        for l0,t0 in nodes:
            for s in sums:
                rem = s-p*(l0+t0)
                for dl in range(max(0,rem-p+1), min(p-1,rem)+1):
                    l = p*l0+dl
                    t = p*t0+rem-dl
                    val = harmonic(h,t)-harmonic(h,l)
                    if (val*goal.denominator-goal.numerator) % mod == 0:
                        nxt.add((l,t))
        if not nxt:
            return h
        nodes = nxt
    raise ArithmeticError(("tree survives", p,j,a, len(nodes), min(nodes)))


def main():
    depths = {}
    small_cases = []
    verified = bad = 0
    for p in range(2,80):
        if any(p % d == 0 for d in range(2,p)):
            continue
        harmonic = harmonic_evaluator(p)
        v, b = direct_checks(p,harmonic)
        verified += v
        bad += b
        for j,g,a,w in parameters(p):
            small_cases.extend(small(p,j,g,a,w))
            depths[p,j,a] = height(p,j,g,a,w,harmonic)
    print('parameters',len(depths),'outside',sum(x == 0 for x in depths.values()),
          'nonintegral',sum(x == -2 for x in depths.values()),
          'sharpened',sum(x == -1 for x in depths.values()))
    print('max_depth',max(depths.values()),'deepest',max(depths, key=depths.get))
    print('small_cases',len(small_cases),'max_k',max(row[-1] for row in small_cases))
    print('harmonic_checks',verified,'negative_controls',bad,'solutions',0)


if __name__ == '__main__':
    main()
