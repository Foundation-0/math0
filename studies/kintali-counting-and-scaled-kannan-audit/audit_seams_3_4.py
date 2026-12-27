"""Projected teams, fixed tapes, clocks, and scaled Kannan. All numerical tests are exact."""
import os
os.environ["CUDA_VISIBLE_DEVICES"] = ""
from fractions import Fraction as F
from itertools import product
from math import factorial, isqrt


def check(ok, *where):
    if not ok:
        raise ArithmeticError(where)


def root(x, d):
    if d == 1:
        return x
    if d == 2:
        return isqrt(x)
    if d == 4:
        return isqrt(isqrt(x))
    lo, hi = 0, 1 << ((x.bit_length()+d-1)//d)
    while hi-lo > 1:
        mid = (lo+hi)//2
        if mid**d <= x:
            lo = mid
        else:
            hi = mid
    return lo


def field(a, b, modulus=11):
    # GF(8) = F2[t]/(t^3+t+1) or GF(4) with modulus t^2+t+1.
    v = 0
    while b:
        if b & 1:
            v ^= a
        a <<= 1
        if a.bit_length() == modulus.bit_length():
            a ^= modulus
        b >>= 1
    return v


def teams():
    # K=E=GF(8), r=1, D=v=M=d=2, J=3, u=2, kappa=3.
    # P_i=(X+c_i)(Y+b_i)(Z+z_i); target f_j=X*Y+Z+j.
    K = range(8)
    table = [[field(x, y) for y in K] for x in K]
    check(all(sorted(row) == list(K) for row in table[1:]), "field")
    beta_points = range(3)
    def theta(c, i):
        return c >> i & 1
    for desired in product(range(2), repeat=3):
        c = sum(v << i for i, v in enumerate(desired))
        for beta in beta_points:
            check(theta(c, beta) == desired[beta], "1294")
            for j, y in product(range(3), K):
                f = table[c][y] ^ beta ^ j
                check(f == (field(c, y) ^ beta ^ j), "projected row")
    cases = 0
    for z0, z1 in product(beta_points, repeat=2):
        beta = next(t for t in beta_points if t not in (z0, z1))
        for c0, c1, b0, b1 in product(K, repeat=4):
            missed = set()
            for c in K:
                for j, (bad, b, zero) in enumerate(((c0, b0, z0), (c1, b1, z1))):
                    slope = table[c ^ bad][beta ^ zero]
                    # Player f agrees with target at beta, source is target+P.
                    f = (beta ^ j, c)
                    source = (f[0] ^ table[b][slope], f[1] ^ slope)
                    diff = (f[0] ^ source[0], f[1] ^ source[1])
                    check(diff[0] == table[diff[1]][b], "1261", c, b)
                    check((diff == (0, 0)) == (c == bad), "1256")
                    if diff == (0, 0):
                        missed.add(theta(c, beta))
            check(missed == {theta(c0, beta), theta(c1, beta)}, "1268")
            cases += 1
    # Nontrivial packing: K=F2, E=GF(4), r=2. The coefficients
    # of 1,t unpack uniquely, also when b is outside K.
    for b, a0, a1 in product(range(4), repeat=3):
        packed = (a0 ^ b, a1 ^ 1)
        unpacked = [[x >> j & 1 for x in packed] for j in range(2)]
        back = tuple(sum(unpacked[j][i] << j for j in range(2)) for i in range(2))
        check(back == packed and back[1] != a1, "1210")
        check(back[0] ^ field(back[1], b, 7) == a0 ^ field(a1, b, 7), "root")
    # Recovery for every slot agreement pattern and all share sums on
    # differing slots. For equal slots z_i is the source argument.
    for alpha, a, z in product(range(8), range(2), range(8)):
        z = (z & ~alpha) | (a*alpha)
        def g(x):
            return sum(((alpha >> i) & 1) * int(x & (7 ^ (1 << i)) == 7 ^ (1 << i))
                       for i in range(3)) % 2
        check(g(z) ^ g(z ^ (a*alpha)) == a*(alpha == 7), "1191")
    return cases


def descriptor(k):
    """Return z describing a conservative tail 2^(2^z). Never expand that integer."""
    h, B = 40*(k+1), 4*(k+1)
    A = 8*B+1
    r = v = M = 1000*(h+1)*A
    D = 1 << (r-1).bit_length()
    kap, J = r*D+D-1, D*(M-1)+1
    beta = 8*kap*v*M*J
    inveta = 128*beta**(h+1)
    d = 1+8*B*inveta
    delta = max(1, (J*v)**h, D*d)
    L = 1+4*(B+1)*inveta
    Adeg = delta.bit_length()+4
    R = 2**16+L+Adeg+h+B+kap+J+d+inveta
    C = R**16
    inv_eps = max(64, 4*inveta)
    z = max(1 << 40, (128*C*inv_eps)**2)
    return locals()


def tail_tests():
    stats = []
    for k in (1, 8):
        p = descriptor(k)
        h, B, A, kap, J, r, D, R, z = (p[s] for s in "h B A kap J r D R z".split())
        theta, eps = F(1, 1000*(h+1)), F(1, p["inv_eps"])
        check(D & (D-1) == 0 and r <= D < 2*r and F(A, 2*r) <= theta, "3026")
        check(1+kap*r*r <= 2*kap*r*r and r*D <= kap and r*(D-1) <= kap, "counts")
        check(1 <= J <= R and R > p["L"]+p["Adeg"], "parameters")
        check((128*p["C"]*p["inv_eps"])**2 <= z, "3020")
        check(z.bit_length() > 32*R.bit_length() and 128*p["inveta"]*kap*r*r*(J+1) < z, "all-tail")
        check(F(1, 10)+eps < F(1, 8) and F(3, 8)+eps < F(1, 2), "work")
        check(F(1, 10)+F(2, 64)+F(1, 100)+eps < F(1, 3), "p")
        check((h+2)*theta < F(1, 100), "summation")
        check(J <= p["C"] and 2*r*r*kap*J < z, "indicator")
        stats.append((k, p["L"].bit_length(), z.bit_length()))
    # Exact recurrence and a closed majorant, on tractable prefixes only.
    for delta in (1, 2, 3, 17, 257, descriptor(1)["delta"]):
        A = delta.bit_length()+4
        degree = 1
        for i in range(513):
            j = (delta*degree).bit_length()
            check(degree.bit_length()-1 <= (A+i)**2 and j <= 2*(A+i)**2, "degree")
            degree *= 1+2*j
    # Actual all-tail integer guards of section 6, conditional on the p cap.
    for e in range(64, 514):
        for n in (2**e-1, 2**e, 2**e+1):
            t = (n.bit_length()-1)//64
            T = 1 << t
            s, p = isqrt(n), root(n, 3)
            L, rem = divmod(n-s, T)
            check(L >= 2**16*T**11*(s+p), "2039", e)
            check(L >= s+p+isqrt(n)+1+t and n-s == rem+T*L, "2067")
            check(rem+(T-1)*L+s+p == n-L+p and 0 <= rem < T, "2051")
            # M0=2^(s+p+2) checked by comparing exponents.
            check(s+p+2 > s+p >= s and s+p+2 <= n, "2041")
    return stats


def tape_sort(values):
    runs = [[x] for x in values]
    while len(runs) > 1:
        out = []
        for i in range(0, len(runs), 2):
            if i+1 == len(runs):
                out.append(runs[i])
                break
            x, y = runs[i], runs[i+1]
            a = b = 0
            run = []
            while a < len(x) or b < len(y):
                if b == len(y) or (a < len(x) and x[a] <= y[b]):
                    run.append(x[a])
                    a += 1
                else:
                    run.append(y[b])
                    b += 1
            out.append(run)
        runs = out
    return runs[0] if runs else []


def tape():
    for keys in product(range(3), repeat=7):
        req = tape_sort([(k, i) for i, k in enumerate(keys)])
        src = [(0, 9), (1, 0), (2, 3)]
        answers = []
        j = 0
        for k, i in req:
            while src[j][0] < k:
                j += 1
            answers.append((i, src[j][1]))
        check(tape_sort(answers) == [(i, src[k][1]) for i, k in enumerate(keys)], "1940")
    check(2**3*3**8 < 4**8, "1750")
    count = 0
    for t in range(65):
        for b in (1, 2, 7, 113, 2**30):
            T = 1 << t
            L = (1 << 16)*T**11*b
            k, l, a, s = T, L, b, F(L)
            for i in range(t+1):
                check(2**14*a <= s <= l and k*l <= T*L, "1896", t, i)
                check(4**i*s >= L-b*1028**i >= L//2 and a+1 <= 257**i*(b+1), "1891")
                if k == 1:
                    check(i == t and a+l-s <= l, "leaf")
                    break
                d = 128*(a+1)
                r = d-1
                check(d//16 > a and 2*a-d//8 < -1 and (s-r)/8 > r+a, "1752-1774")
                check(max(d+2*a, l+r+a) <= k*l and r <= 256*a, "1781")
                # Dividing by Q0 before exponentiation avoids astronomical tables.
                common = (k-1)*r+k*(l-r)-k*l
                check(2*(1 << (common+d)) + (1 << (common+r)) == 5, "1910")
                k, l, a, s = k//2, 2*(l-r), a+2*r, (s-r)/4
                count += 1
    return count


def network():
    # A stage can independently transpose each pair. Accumulate closures
    # one switch at a time, discarding duplicate routed permutations.
    for m in range(1, 4):
        n = 1 << m
        seen = {tuple(range(n))}
        for b in [*range(m), *reversed(range(m))]:
            for i in range(n):
                j = i ^ (1 << b)
                if i < j:
                    seen |= {x[:i]+(x[j],)+x[i+1:j]+(x[i],)+x[j+1:] for x in seen}
        check(len(seen) == factorial(n), "2695", m)
    # All tape records on four time steps and two cells. Initial symbols 0,1.
    valid = 0
    for bits in product((0, 1), repeat=12):
        records = [(bits[t], t, bits[t+4], bits[t+8]) for t in range(4)]
        mem = [0, 1]
        sequential = True
        for a, _, read, write in records:
            sequential &= mem[a] == read
            mem[a] = write
        ordered = tape_sort(records)
        local = all(read == (a if i == 0 or ordered[i-1][0] != a else ordered[i-1][3])
                    for i, (a, _, read, _) in enumerate(ordered))
        check(local == sequential, "2700", records)
        valid += int(local)
    check(valid == 256, "tape counts")
    return len(seen), valid


def carry_save():
    count = 0
    for d in range(1, 15):
        for bits in product((0, 1), repeat=d):
            layer = list(bits)
            while len(layer) > 2:
                size = len(layer)
                out = []
                for i in range(0, size-2, 3):
                    x, y, z = layer[i:i+3]
                    out += [x ^ y ^ z, ((x & y) | (y & z) | (x & z)) << 1]
                out.extend(layer[size-size%3:])
                check(3*(len(out)-2) <= 2*(size-2), "2108")
                check(sum(out) == sum(bits) and max(out) < 2**d.bit_length(), "2101")
                layer = out
            check((sum(layer) >= (d+1)//2) == (2*sum(bits) >= d), "2111")
            count += 1
    return count


def clock_and_scaled():
    # Small mock thresholds exercise the exact clock transitions, including drops.
    J = 1
    prev = 1
    drops = 0
    for n in range(2, 65540):
        cap = isqrt(n.bit_length()-1)
        j = max([1]+[i for i in range(2, cap+1) if n >= (i+2)**i])
        a = root(n, j)
        check(j >= J and a <= prev+1 and n < (a+1)**j, "3220")
        check(a-root(a, 4) <= prev-root(prev, 4)+1, "3428")
        drops += int(a < prev)
        J, prev = j, a
    check(drops >= 3, "drop control")
    for c in (1, 2, 17, 1000):
        for j in ((4*c)**6, (4*c)**6+1, (4*c)**9):
            ceil_sqrt = isqrt(j-1)+1
            ceil_two_thirds = root(j*j-1, 3)+1
            check(c*ceil_sqrt+1 <= ceil_two_thirds and c*ceil_two_thirds+1 < j, "3307,3326")
    # Full dyadic intervals, including both sides of ceiling jumps.
    for ell in range(8, 4097):
        n = max(256, (1 << (ell-1))+1)
        check((n-1).bit_length() == ell and 2*ell**2 <= n <= 1 << ell, "m", ell)
        check((2*ell**2+4).bit_length() <= ell**2, "count", ell)
    check(3*2**2 < 16 and (256-1).bit_length() == 8, "coding")
    for s in range(16, 10000):
        check(2**(s-4) > s*s, "real log count", s)
        n = (s*s-1).bit_length()
        check(s*s <= 1 << n < 2*s*s, "Remark 6")
    # A uniform O(s log s) description cannot name all m=2^(s^2)
    # projections. Compare log counts without constructing tables.
    for c in (1, 4, 16, 32):
        power = 2*c+2
        s = 1 << power
        check(c*s*power + 1 < s*s, "description", c, s)
    # First allowed n with nonintegral 2 log s, choosing s=n.
    first = next((n, s) for n in range(1, 7) for s in range(n, 7)
                 if s*s <= 1 << n and s & (s-1))
    check(first == (5, 5) and 2**4 < 5**2 < 2**5, "Remark 6 rounding")
    return drops


def main():
    print("Projected occurrences", teams(), "cutoff (k, bits of L*, bits of z)", tail_tests())
    print("Internal pairing nodes on paths", tape(), "permutations on 8 wires, valid reads", network())
    print("Carry-save inputs", carry_save())
    print("Clock drops", clock_and_scaled(), "scaled counting intervals", 4096-8+1)


if __name__ == "__main__":
    main()
