"""Independent exact oracle for coeff(A, B, k) = [x^k] (1-x)^A (1+x)^B.

Checks, with three independent integer methods (binomial sum, polynomial
multiplication, three-term recurrence), every value certified in the Lean
package, the duality reduction used by the search, and the parity law. It also
re-runs an exhaustive box search of the conjecture region.
Exit code 0 means every check passed.
"""
import sys
from math import comb


def by_sum(A, B, k):
    return sum((-1) ** j * comb(A, j) * comb(B, k - j) for j in range(0, min(A, k) + 1))


def by_poly(A, B):
    p = [1]
    for _ in range(A):
        p = [a - b for a, b in zip(p + [0], [0] + p)]
    for _ in range(B):
        p = [a + b for a, b in zip(p + [0], [0] + p)]
    return p


def by_recurrence(A, B, k):
    # (1 - x^2) f' = ((B - A) - (A + B) x) f  gives
    # (j + 1) c_{j+1} = (B - A) c_j - (A + B - j + 1) c_{j-1}
    N = A + B
    if k > N:
        return 0
    c = [1, B - A]
    for j in range(1, k):
        num = (B - A) * c[j] - (N - j + 1) * c[j - 1]
        if num % (j + 1) != 0:
            raise RuntimeError("recurrence not integral")
        c.append(num // (j + 1))
    return c[k]


def reduced(A, m, k):
    # coeff(A, B, k) = 0 iff sum_i (-1)^i C(k, i) C(m, A - 2i) = 0, m = A + B - 2k
    return sum((-1) ** i * comb(k, i) * comb(m, A - 2 * i) for i in range(A // 2 + 1))


def check(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def main():
    certified = {
        (9, 18, 9): -1709,
        (19, 113, 62): 0, (31, 183, 103): 0, (113, 661, 383): 0,
        (34, 480, 254): 0, (23, 44, 31): 0, (14, 84, 47): 0, (10, 31, 19): 0,
        (9, 9, 9): 0, (2, 79, 36): 0, (3, 31, 12): 0, (5, 62, 28): 0,
        (6, 339, 155): 0, (7, 1022, 496): 0,
    }
    for (A, B, k), v in certified.items():
        s = by_sum(A, B, k)
        p = by_poly(A, B)[k]
        r = by_recurrence(A, B, k)
        check(s == v and p == v and r == v, "certified value mismatch at %r" % ((A, B, k),))
    nvals = 0
    for A in range(0, 26):
        for B in range(0, 26):
            row = by_poly(A, B)
            for k in range(0, A + B + 3):
                s = by_sum(A, B, k)
                pk = row[k] if k < len(row) else 0
                check(s == pk == by_recurrence(A, B, k), "method mismatch %r" % ((A, B, k),))
                check((s - comb(A + B, k)) % 2 == 0, "parity law fails %r" % ((A, B, k),))
                if A <= k and 2 * k <= A + B:
                    m = A + B - 2 * k
                    check((s == 0) == (reduced(A, m, k) == 0), "reduction fails %r" % ((A, B, k),))
                nvals += 1
    # exhaustive box search of the conjecture region with the polynomial method
    zeros = 0
    nbox = 0
    for A in range(9, 61):
        for B in range(A, 401):
            row = by_poly(A, B)
            for k in range(A, (A + B - 9) // 2 + 1):
                nbox += 1
                if row[k] == 0:
                    zeros += 1
    check(zeros == 0, "zero found in box")
    print("ORACLE_OK certified=%d crosschecked=%d box_triples=%d box_zeros=%d"
          % (len(certified), nvals, nbox, zeros))
    return 0


if __name__ == "__main__":
    sys.exit(main())
