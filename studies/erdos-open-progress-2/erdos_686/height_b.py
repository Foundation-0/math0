"""Standalone enumeration of the N=4 approximation strip by convergent cells.

Inputs from the proof for a putative solution with 3 <= k <= 200:
   Y = 2*n+k+1 > k*k, X = 2*m+k+1 >= Y+2*k,
   0 < alpha*Y-X < k/(2*Y), alpha**k = 4.
Only Y is bounded by 2**1024. All operations are exact integers.
"""
from math import prod

LIMIT = 1 << 1024
BITS = 2112
SCALE = 1 << BITS
MOD = 65521


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def valid(N, k, X, Y):
    if any(type(t) is not int for t in (N, k, X, Y)):
        return False
    if N < 2 or k < 2 or Y < k+1 or X < Y+2*k or (X-k-1) % 2 or (Y-k-1) % 2:
        return False
    n = (Y-k-1)//2
    m = (X-k-1)//2
    return prod(range(m+1, m+k+1)) == N*prod(range(n+1, n+k+1))


def check_root(k, A):
    return A**k <= (4 << (BITS*k)) < (A+1)**k


def scaled_root(k):
    target = (4 << (BITS*k))
    a = SCALE + (2*SCALE)//k + 1
    while True:
        b = a + (target//(a**(k-1))-a)//k
        if b >= a:
            require(check_root(k, a), "incorrect root")
            return a
        a = b


def cells(A, low, high):
    """Return (p,q) convergent, (r,s) predecessor, h next digit, e=p*s-r*q.

    Cell is q <= Y < h*q+s. Equal denominators give an empty cell.
    """
    num, den = A, SCALE
    r, s, p, q = 0, 1, 1, 0
    e = 1
    cursor = low
    while den:
        h, rem = divmod(num, den)
        end = h*q+s
        if q and end > cursor:
            require(q <= cursor < end and p*s-r*q == e, "bad cell")
            yield p, q, r, s, h, e
            cursor = end
            if end > high:
                return
        r, s, p, q = p, q, h*p+r, end
        num, den = den, rem
        e = -e
    raise ValueError("continued fraction too short")


def scan(k, table, high, audit=None):
    """table[t] = (t+1)...(t+k) mod MOD for residues t."""
    A = scaled_root(k)
    low = k*k+1
    parity = (k+1) % 2
    inv = (MOD+1)//2
    rhs = [(4*z) % MOD for z in table]
    offset = (-(k+1)*inv) % MOD
    cell_count = pair_count = runs = sieved = 0
    for p, q, r, s, h, e in cells(A, low, high):
        cell_count += 1
        # j=pY-qX, b=e*j, (X,Y)=a(p,q)+b(r,s).
        # a=e*(sX-rY). Necessary parities determine both a and j modulo 2.
        ap = ((s-r) & 1)*parity
        jp = ((p-q) & 1)*parity
        pm, qm, rm, sm = (u*inv % MOD for u in (p,q,r,s))
        near_bottom = q < low
        near_top = h*q+s > high
        for j in range(-jp, (k+1)//2+1, 2):
            b = e*j
            y0 = b*s
            start = (low-1-y0)//q+1 if near_bottom else -(y0//q)+1
            stop = ((high-y0)//q if near_top else h+(s-1-y0)//q)
            if j >= 2:
                # 2*(j-1)*Y < k*q. Bound using floor(Y/q) = a+floor(y0/q).
                stop = min(stop, (k-1)//(2*(j-1)) - y0//q)
            start += (ap-start) & 1
            if start > stop:
                continue
            runs += 1
            pair_count += (stop-start)//2+1
            um, un = offset + b*rm, offset + b*sm
            for a in range(start, stop+1, 2):
                if table[(a*pm+um) % MOD] != rhs[(a*qm+un) % MOD]:
                    continue
                X, Y = a*p+b*r, a*q+y0
                require(low <= Y <= high and q <= Y < h*q+s, "incorrect Y")
                require(p*Y-q*X == j and X % 2 == Y % 2 == parity, "wrong basis")
                sieved += 1
                if audit is not None:
                    audit.add((X,Y))
                if valid(4, k, X, Y):
                    raise RuntimeError(("counterexample to exclusion", k, X, Y))
    return cell_count, runs, pair_count, sieved


def self_test():
    # Set all residues to zero so every enumerated pair is recorded.
    # Check inclusion of a separate small-strip scan by exact powers.
    for k in range(3,17):
        found = set()
        high = 2048+k
        scan(k, [0]*MOD, high, found)
        x = k*k
        for y in range(k*k+1, high+1):
            while (x+1)**k < 4*y**k:
                x += 1
            if x % 2 == y % 2 == (k+1) % 2 and 4*(2*y*y)**k < (2*x*y+k)**k:
                require((x,y) in found, "strip omission")
    good = [(9,3,54,26), (16,3,30,12), (36,2,17,3), (19600,3,98,4)]
    bad = []
    for row in good:
        require(valid(*row), "positive control")
        for pos, changes in enumerate(((-1,1), (-1,1), (-2,-1,1,2), (-2,-1,1,2))):
            for delta in changes:
                edited = list(row)
                edited[pos] += delta
                bad.append(edited)
    # First case has exact target ratio with overlapping blocks.
    bad.extend([(4,3,6,4), (4,1,8,2), (4,2,3,1), (4,2,7,1),
                (4,3,2,-2), (4,2,True,3), (9,True,54,26)])
    for row in bad:
        require(not valid(*row), "accepted negative control")
    root = scaled_root(7)
    for wrong in (root-1, root+1):
        require(not check_root(7, wrong), "bad root accepted")
    return len(bad)+2


def main():
    # k=2 gives (2Y-X)(2Y+X)=3 and 2Y+X>3, impossible.
    controls = self_test()
    totals = [0,0,0,0]
    table = [1]*MOD
    for k in range(1,201):
        table = [(i+k)*v % MOD for i,v in enumerate(table)]
        if k < 3:
            continue
        counts = scan(k, table, LIMIT)
        totals = [a+b for a,b in zip(totals, counts)]
    print("N=4 k=2..200 Y<=2^1024 solutions=0")
    print("cells=%d progressions=%d candidates=%d full_checks=%d" % tuple(totals))
    print("negative_controls=%d/%d" % (controls, controls))


if __name__ == "__main__":
    main()
