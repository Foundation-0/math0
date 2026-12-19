"""Second, independent search for Local(m,h) (Erdos 155, ENDPOINT.md Theorem 3).

Different from local_gap.c: instead of choosing all of P and then all of Q, it uses the
reformulation below and chooses P and Q' level by level.

Write Q' = {h - q : q in Q} = {q'_0 < ... < q'_m}, so q'_m = h, and P = {0 = p_0 < ... < p_m}.
The split inequality for every i in [0, h+1] is equivalent to p_j <= q'_j for all j
(|P n [0,x]| >= |Q' n [0,x]| for all x).  P and Q have disjoint positive-difference sets and are
Sidon exactly when the C(m+1,2) differences of P and the C(m+1,2) differences of Q' are all
distinct, which one bit mask tracks.

usage: local_gap2.py m mixed hstart [hend]   (mixed=0 drops p_j <= q'_j)
For each h from hstart to hend (default: first feasible h) prints infeasible/feasible and a witness.
"""
import sys


# Least lengths of Sidon sets with 1..8 marks (A003022): a set with t marks has length >= LEN[t].
LEN = (0, 0, 1, 3, 6, 11, 17, 25, 34)


def feasible(m, h, mixed):
    p = [0] * (m + 1)
    q = [0] * (m + 1)

    def add(arr, k, x, mask):
        for j in range(k):
            bit = 1 << (x - arr[j])
            if mask & bit:
                return -1
            mask |= bit
        return mask

    def level(j, mask):
        if j > m:
            return True
        for x in range(p[j - 1] + 1, h + 1):
            mx = add(p, j, x, mask)
            if mx < 0:
                continue
            if x + LEN[m - j + 1] > h:
                break
            p[j] = x
            lo = q[j - 1] + 1
            if mixed and lo < x:
                lo = x
            if j == m:
                lo = max(lo, h)
            for y in range(lo, h - LEN[m - j + 1] + 1):
                my = add(q, j, y, mx)
                if my < 0:
                    continue
                q[j] = y
                if level(j + 1, my):
                    return True
        return False

    for q0 in range(0, h + 1):
        q[0] = q0
        if level(1, 0):
            return list(p), [h - v for v in reversed(q)]
    return None


def main():
    m, mixed, h0 = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    h1 = int(sys.argv[4]) if len(sys.argv) > 4 else None
    h = h0
    while h1 is None or h <= h1:
        res = feasible(m, h, mixed)
        if res is None:
            print('m=%d mixed=%d h=%d infeasible' % (m, mixed, h))
        else:
            print('m=%d mixed=%d h=%d feasible P=%s Q=%s' % (m, mixed, h, ','.join(map(str, res[0])), ','.join(map(str, res[1]))))
            if h1 is None:
                return 0
        h += 1
    return 0


sys.exit(main())
