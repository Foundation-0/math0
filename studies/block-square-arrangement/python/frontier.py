"""Reverse checks. Disjoint support masks, minimum columns, rational bounds."""
import hashlib
from fractions import Fraction as Q
from functools import cache


def verify(test, detail):
    if not test:
        raise ValueError(detail)


def masks(s):
    # Each label picks any subset of sites. Project onto each axis.
    options = []
    for bits in range(1 << (s*s)):
        rows = cols = 0
        for i in range(s):
            for j in range(s):
                if bits & (1 << (s*i+j)):
                    rows |= 1 << i
                    cols |= 1 << j
        verify(bits.bit_count() <= rows.bit_count()*cols.bit_count(), bits)
        options.append((rows, cols, bits.bit_count()))

    @cache
    def remaining(labels, spare_rows, spare_cols):
        if labels == 0:
            return {(): 1}
        result = {}
        for r, c, n in options:
            if (r & spare_rows) != r or (c & spare_cols) != c:
                continue
            for tail, ways in remaining(labels-1, spare_rows ^ r, spare_cols ^ c).items():
                key = (n,) + tail
                result[key] = result.get(key, 0) + ways
        return result

    available = (1 << s)-1
    counts = remaining(3, available, available)
    for a in range(s*s+2):
        for b in range(s*s+2):
            for c in range(s*s+2):
                profile = a, b, c
                verify((profile in counts) == (columns(profile, s) <= s), profile)
    if s == 2:
        verify((1, 2, 0) not in counts, 'area alone')
        for x, y in ((1, 12), (1, 10)):
            r1, c1, n1 = options[x]
            r2, c2, n2 = options[y]
            verify(not x & y and (n1, n2) == (1, 2) and
                   bool(r1 & r2) != bool(c1 & c2), 'one axis')
    return sum(counts.values())


@cache
def columns(vector, available):
    """Minimum total columns using at most available rows, with no balancing rule."""
    if not vector:
        return 0
    left, last = vector[:-1], vector[-1]
    if not last:
        return columns(left, available)
    best = 10**9
    for rows in range(1, min(last, available)+1):
        needed = 1+(last-1)//rows
        candidate = needed+columns(left, available-rows)
        if candidate < best:
            best = candidate
    return best


def optimum(v):
    lo, hi = -1, sum(v)
    while hi-lo > 1:
        guess = (lo+hi) >> 1
        if columns(v, guess) > guess:
            lo = guess
        else:
            hi = guess
    verify(columns(v, hi) <= hi and (not hi or columns(v, hi-1) >= hi), v)
    return hi


@cache
def local(n):
    # Search the integer hyperbola, from a single row to its diagonal.
    if not n:
        return 0, 0
    r = 1
    best = n+1
    while True:
        c = -(-n//r)
        best = min(best, r+c)
        if r >= c:
            break
        r += 1
    verify((best-1)**2 < 4*n <= best**2 and (r-1)**2 < n <= r*r, n)
    return best, r


def charge_large(n):
    # Binary search also handles the very large scales from padBound.
    i, j = 0, 2 << ((n.bit_length()+1)//2)
    while i < j:
        middle = (i+j)//2
        if (middle >> 1)*((middle+1) >> 1) < n:
            i = middle+1
        else:
            j = middle
    return i


@cache
def bracket(v):
    if not v:
        return Q(0), Q(0)
    high = Q(1)
    while high*high < v:
        high += 1
    for _ in range(6):
        high = (high + v/high)/2
    return v/high, high


def classify(vector, factor):
    lower = upper = Q(0)
    for count in vector:
        left, right = bracket(count*factor)
        lower += left
        upper += right
    cut = -(-upper.numerator // upper.denominator)
    verify(cut-1 < lower <= upper <= cut and (lower == cut or upper < cut), vector)
    return cut, lower == cut, upper


def profiles(width, floor=0):
    if width == 0:
        yield ()
        return
    for item in range(floor, 16):
        for tail in profiles(width-1, item):
            yield (item,) + tail


def enlarged(vector, multiplier):
    counts = tuple(item * multiplier**2 for item in vector)
    p = [local(item)[0] for item in counts]
    total = sum(p)
    square_defect = sum(w*w - 4*c for w, c in zip(p, counts))
    limit = total*total-square_defect
    verify(0 <= limit <= total*total, (counts, 'envelope'))
    verify((not square_defect) == all(local(n)[1]**2 == n for n in vector), vector)
    if not square_defect:
        verify(total == 2*multiplier*sum(local(n)[1] for n in vector), counts)
    floors = [max(0, a-1) for a in p]
    verify(sum(floors)+len(counts) >= total and sum(floors)**2 <= limit, p)
    for j, item in enumerate(counts):
        verify(floors[j]**2 <= 4*item <= p[j]**2, item)
        for k in range(j):
            verify(16*item*counts[k] <= (p[j]*p[k])**2, (j, k))
    predicted = total//2 + total%2
    if multiplier <= 3:
        answer = optimum(counts)
        verify(answer == predicted, (vector, multiplier))
        return answer
    # The one-label minima give a lower bound. Assign all long sides in
    # pairs, one to each axis, and compare the resulting row and column sums.
    short = sum(b//2 for b in p)
    odds = [b for b in p if b % 2]
    out = short + len(odds[::2])
    verify(out == predicted and 2*out-1 <= total <= 2*out, p)
    return out


def scalar_checks():
    for x in range(45):
        for y in range(45):
            verify((x+y)**2 == x*x+2*x*y+y*y and (x*y)**2 == x*x*y*y, (x, y))
            verify((x*x < y*y) == (x < y) and (x-y)**2 == (x+y)**2-4*x*y, (x, y))
            verify(4*x*(x+1) == (x+x+1)**2-1 and 2*x*y <= x*x+y*y, (x, y))
            verify(28*x*x+21*y*y-12*(x+y)**2 == (4*x-3*y)**2, (x, y))
            if y:
                rest = x
                quotient = 0
                while rest >= y:
                    rest -= y
                    quotient += 1
                verify(x == quotient*y+rest < (quotient+1)*y, x)
                if not (x*x) % (y*y):
                    verify(rest == 0 and quotient**2*y**2 == x**2, x)
            for z in range(7):
                verify(((x+z) <= (y+z)) == (x <= y), (x, y, z))
                verify((x*y)*z == x*(y*z) and x*(y+z) == x*y+x*z, x)
                if z:
                    verify((z*x == z*y) == (x == y), z)
                if z <= x+y:
                    verify(any(j <= x and z-j <= y for j in range(z+1)), z)
                if x+y <= z+z and y <= x+1:
                    verify(y <= z, z)
                for w in range(4):
                    verify(x+y+(z+w) == (x+z)+(y+w) and x*y*(z*w) == x*z*(y*w), x)
                    if x+y == z+w and z >= x and w >= y:
                        verify((x, y) == (z, w), (x, y))
    for area in range(5001):
        p, r = local(area)
        verify(p == charge_large(area) and (p+1)//2 == r, area)
        verify(3*p*p <= 16*area and 3*(2*r-p) <= p, area)
        if area > 6:
            verify(4*area*area-3*(area+1)**2 >= 0, area)
        verify(0 <= area-max(0, area-1) <= 1, area)


def examples():
    verify(optimum((1, 1)) == 2 and optimum((1, 2)) == 3 and optimum((2, 2)) == 3, 2)
    verify(optimum((3, 5)) == 5 and optimum((12, 20)) == 8, 4)
    verify(classify((5, 3), Q(1))[2]**2 < Q(189, 12) < 16, 'gap')
    for m in range(101):
        verify(2*local(2)[1] == 4 and local(2)[0]*m <= 2*(2*m-m//2), m)
        verify(local(3)[0]*m == 4*m < local(3)[0]*(m+1), m)
        verify((m+1) <= 2**m <= 3**m and 1**m == 1, m)
        if m:
            verify(local(m*m)[0]+local(4*m*m)[0] == 6*m < 2*local(3*m*m)[0], m)
        if m >= 2:
            verify(3*(m+1) <= (m+m)**2, m)
            for v in range(1, m+1):
                # The nearest enlargement with this denominator is the hardest.
                verify(Q(3*(m+1)**2, (m+m)**2) <= Q(3, 4)*Q(v+1, v)**2, (m, v))
        if m <= 10:
            verify(optimum((2,)*m) == 2*m-m//2 and optimum((3,)*m) == 2*m, m)


def run():
    scalar_checks()
    examples()
    print('valid_grids', *(masks(i) for i in (0, 1, 2, 3)))
    columns.cache_clear()
    fingerprint = hashlib.sha256()
    tally = [0]*5
    for k in (0, 1, 2, 3, 4):
        for vector in profiles(k):
            targets = tuple(enlarged(vector, b) for b in [1, 2, 3, 4, 8, 9, 27])
            ordinary = sum(local(c)[1] for c in vector)
            odd = sum(local(c)[0] % 2 for c in vector)
            minimum = targets[0]
            verify(minimum+odd//2 == ordinary and 3*ordinary <= 4*minimum, vector)
            start, equality, top = classify(vector, Q(1))
            sufficient = classify(vector, Q(4, 3))[0]
            verify(start <= minimum <= sufficient, vector)
            verify(equality == (ordinary == start and all(local(c)[1]**2 == c for c in vector)), vector)
            tally[0] += 1
            for budget in range(17):
                achievable = columns(vector, budget) <= budget
                verify(achievable == (minimum <= budget) == (2*(ordinary-budget) <= odd), vector)
                verify(not achievable or budget >= 3 or ordinary <= budget, vector)
                verify(achievable or not (start <= budget <= 3), vector)
                maybe = top < budget or equality and budget == start
                verify(maybe == (start <= budget), vector)
                for t, threshold in zip([1, 2, 3, 4, 8, 9, 27], targets):
                    if not maybe:
                        verify(budget*t < threshold, (vector, t))
                    if equality and maybe:
                        verify(budget*t >= threshold, (vector, t))
                tally[1] += 1
                tally[2] += achievable
                tally[3] += achievable and ordinary > budget
                tally[4] += bool(maybe and not achievable)
            # A rational approximation from above gives the first strict side
            # a certificate with a small denominator for testing the padding law.
            strict = start+equality
            denom = 1
            while -(-(top**2*denom).numerator//(top**2*denom).denominator) >= strict*strict*denom:
                denom *= 2
            bound = denom*strict*strict*k
            verify(sum(charge_large(v*bound**2) for v in vector) <= 2*strict*bound, vector)
            for q in [2, 3]:
                exponent = 0
                while q**exponent < bound:
                    exponent += 1
                factor = q**exponent
                cost = sum(charge_large(c*factor*factor) for c in vector)
                verify(cost <= 2*factor*start, (vector, q))
            record = vector, targets, start, sufficient, equality, odd
            fingerprint.update(str(record).encode())
        columns.cache_clear()
    print('profiles decisions fits saved repairable', *tally)
    print('outcomes_sha256', fingerprint.hexdigest())
    print('boundaries 1,2:3 2,2:3 3,5:5 12,20:8 cutoff_squared=3/4')


if __name__ == "__main__":
    run()
