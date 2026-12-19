"""First checker for the Erdos #243 records: reduced-fraction pseudo-greedy orbit, exact integers.

Independent of orbit_cook.c (which uses unreduced Cook coordinates C_n, D_n with GMP).
No floats, no assert statements.  Usage: python3 -B -I orbit_reduced.py data.txt
Prints one line "ID VERDICT" per record, then a summary line.
"""
import sys
from math import gcd

MOD = 1000000007
CAP = 64


class Bad(Exception):
    pass


def need(cond, why):
    if not cond:
        raise Bad(why)


def to_int(tok):
    t = tok[1:] if tok[:1] == "-" else tok
    need(t.isdigit(), "not an integer: " + tok)
    return int(tok)


def is_prime(n):
    if n < 2:
        return False
    f = 2
    while f * f <= n:
        if n % f == 0:
            return False
        f += 1
    return True


def walk(c, d, steps):
    """Return list of (e, g, a) for up to `steps` steps, plus final (c, d)."""
    hist = []
    while c != 1 and len(hist) < steps:
        q, r = divmod(d, c)
        if r + r > c:
            e = r - c
        else:
            e = r
        a = (d - e) // c + 1
        num = c - e
        den = d * a
        g = gcd(num, den)
        hist.append((e, g, a))
        c, d = num // g, den // g
    return hist, c, d


def start_ok(c, d):
    need(c >= 1 and d >= 1, "nonpositive start")
    need(c < d, "start not in (0,1)")
    need(gcd(c, d) == 1, "start not reduced")


def check_orb(f):
    need(len(f) == 5, "ORB arity")
    c, d, k = to_int(f[0]), to_int(f[1]), to_int(f[2])
    start_ok(c, d)
    need(0 <= k <= CAP, "K out of range")
    claimed = [] if f[3] == "-" else [to_int(x) for x in f[3].split(",")]
    need(len(claimed) == k, "error list length != K")
    hist, cf, df = walk(c, d, CAP)
    need(cf == 1, "orbit did not terminate within cap")
    need(len(hist) == k, "termination step mismatch")
    need([h[0] for h in hist] == claimed, "error list mismatch")
    need(df % MOD == to_int(f[4]), "final denominator digest mismatch")


def check_run(f):
    need(len(f) == 5, "RUN arity")
    c, d, n0, ln, ell = (to_int(x) for x in f)
    start_ok(c, d)
    need(n0 >= 0 and ln >= 1, "bad run indices")
    hist, _, _ = walk(c, d, n0 + ln + 1)
    need(len(hist) > n0 + ln, "orbit too short for maximality check")

    def plus_one(i):
        return hist[i][0] == -1 and hist[i][1] == 1

    for i in range(n0, n0 + ln):
        need(plus_one(i), "step is not +1/no-reduction")
    need(not plus_one(n0 + ln), "run not maximal on the right")
    need(n0 == 0 or not plus_one(n0 - 1), "run not maximal on the left")
    need(is_prime(ell), "ell not prime")
    need(hist[n0][2] % ell == 0, "ell does not divide a_N")
    need(ln < ell, "Lemma 3 violated")


def check_syl(f):
    need(len(f) >= 1, "SYL arity")
    k = to_int(f[0])
    need(k >= 1 and len(f) == k + 3, "SYL arity")
    a = [to_int(x) for x in f[1:k + 1]]
    p, q = to_int(f[k + 1]), to_int(f[k + 2])
    need(a[0] >= 1, "nonpositive term")
    for i in range(k - 1):
        need(a[i] < a[i + 1], "not strictly increasing")
    need(a[-1] >= 2, "a_k < 2")
    need(q >= 1 and p >= 1 and gcd(p, q) == 1, "P/Q not in lowest terms")
    num, den = 0, 1
    for x in a[:-1]:
        num, den = num * x + den, den * x
    num, den = num * (a[-1] - 1) + den, den * (a[-1] - 1)
    need(num * q == den * p, "sum mismatch")


def check_cex(f):
    need(len(f) == 2, "CEX arity")
    c, d = to_int(f[0]), to_int(f[1])
    start_ok(c, d)
    _, cf, _ = walk(c, d, CAP)
    need(cf != 1, "claimed non-terminating orbit terminates")
    raise Bad("non-termination cannot be certified by finite computation")


CHECKS = {"ORB": check_orb, "RUN": check_run, "SYL": check_syl, "CEX": check_cex}


def main():
    total = agree = neg = neg_rej = 0
    with open(sys.argv[1], encoding="ascii") as handle:
        lines = handle.read().splitlines()
    for line in lines:
        s = line.split("#", 1)[0].split()
        if not s:
            continue
        rid, expect, typ, fields = s[0], s[1], s[2], s[3:]
        try:
            fn = CHECKS.get(typ)
            need(fn is not None, "unknown record type")
            fn(fields)
            verdict = "ACCEPT"
        except Bad:
            verdict = "REJECT"
        print(rid, verdict)
        total += 1
        agree += verdict == expect
        if expect == "REJECT":
            neg += 1
            neg_rej += verdict == "REJECT"
    print(f"SUMMARY records={total} agree={agree}/{total} negative_controls={neg_rej}/{neg}")
    return 0 if agree == total else 1


if __name__ == "__main__":
    sys.exit(main())
