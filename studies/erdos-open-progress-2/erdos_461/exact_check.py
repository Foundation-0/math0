"""Exact checks of the finite values of F(t) = min_n f(n,t) for Erdős #461.

1. Exhaustive scan of n over a full period for 2 <= t <= 9, with s_t computed by
   trial division (no capped-valuation model).
2. A second implementation of the exact branch-and-bound search in the capped
   valuation model for 5 <= t <= 31, written independently of exact/fmin.c.
   `python3 exact_check.py --second-search LO HI` runs it on a longer range.
3. For every certificate line of exact/fmin_5_56.txt, an integer n is assembled by
   the Chinese remainder theorem and f(n,t) is computed from the integers
   n+1, ..., n+t by trial division.  This certifies F(t) <= value for 5 <= t <= 56.
   The minimisers recorded in exact/brute_2_13.txt (full-period scan in C) are
   checked the same way.
4. The same integer check for the annealing witnesses in search/ (t = 100, ..., 1600),
   which give upper bounds only.
Negative controls: each certificate is also checked against the value minus one and
plus one, and each must be rejected.
"""
from pathlib import Path

HERE = Path(__file__).resolve().parent


def primes_below(t):
    out = []
    for p in range(2, t):
        if all(p % q for q in out if q * q <= p):
            out.append(p)
    return out


def cap_modulus(p, t):
    k, q = 0, 1
    while q <= t:
        q *= p
        k += 1
    return k, q


def smooth_part(m, primes):
    s = 1
    for p in primes:
        while m % p == 0:
            m //= p
            s *= p
    return s


def f_value(n, t):
    primes = primes_below(t)
    return len({smooth_part(n + x, primes) for x in range(1, t + 1)})


def full_period_min(t):
    primes = primes_below(t)
    period = 1
    for p in primes:
        period *= cap_modulus(p, t)[1]
    labels = [smooth_part(m, primes) for m in range(1, period + t)]
    best = t + 1
    for n in range(period):
        d = len(set(labels[n:n + t]))
        if d < best:
            best = d
    return best


def vcap(m, p, k):
    v = 0
    while v < k and m % p == 0:
        m //= p
        v += 1
    return v


def dfs_min(t, upper):
    """Least number of classes below `upper` in the capped model, or `upper` if none.

    Branch and bound over residues n mod p^K for p <= t/2, smallest prime first, with
    the exact leaf rule for p > t/2.  Since `upper` is attained by a checked witness,
    a return value equal to `upper` proves F(t) = upper.
    """
    primes = primes_below(t)
    small = [p for p in primes if 2 * p <= t]
    large = [p for p in primes if 2 * p > t]
    patterns = []
    for p in small:
        k, q = cap_modulus(p, t)
        seen = set()
        for r in range(q):
            seen.add(tuple(vcap(r + x, p, k) for x in range(1, t + 1)))
        patterns.append(sorted(seen))

    def completion(labels):
        size = {}
        for lab in labels:
            size[lab] = size.get(lab, 0) + 1
        for p in large:
            ok = False
            for c in range(1, p + 1):
                a = labels[c - 1]
                if c + p > t:
                    ok = size[a] == 1
                else:
                    b = labels[c + p - 1]
                    ok = (size[a] == 1 and size[b] == 1) or (a == b and size[a] == 2)
                if ok:
                    break
            if not ok:
                return 1
        return 0

    best = [upper]

    # relabel to keep integers small: canonical class indices after each refinement
    def canon(labels):
        index = {}
        return tuple(index.setdefault(lab, len(index)) for lab in labels)

    def rec_canon(level, labels):
        ncls = len(set(labels))
        if ncls >= best[0]:
            return
        if level == len(patterns):
            value = ncls + completion(labels)
            if value < best[0]:
                best[0] = value
            return
        for pat in patterns[level]:
            rec_canon(level + 1, canon(tuple(lab * 8 + v for lab, v in zip(labels, pat))))

    rec_canon(0, tuple([0] * t))
    return best[0]


def crt(pairs):
    n, mod = 0, 1
    for r, q in pairs:
        k = ((r - n) * pow(mod, -1, q)) % q
        n, mod = n + mod * k, mod * q
    return n % mod


def check_claim(n, t, claimed):
    if f_value(n, t) != claimed:
        raise ValueError(("certificate value disagrees", t, claimed))


def certify(n, t, claimed, controls):
    check_claim(n, t, claimed)
    for wrong in (claimed - 1, claimed + 1):
        try:
            check_claim(n, t, wrong)
        except ValueError:
            controls[0] += 1
        else:
            raise RuntimeError(("accepted a wrong value", t, wrong))


def parse_fmin(line):
    fields = line.split()
    t = int(fields[0].split("=")[1])
    value = int(fields[1].split("=")[1])
    pairs = []
    for item in fields[3:]:
        p, rest = item.split(":")
        r, q = rest.split("/")
        pairs.append((int(p), int(r), int(q)))
    return t, value, pairs


def main():
    controls = [0]
    brute = {}
    for t in range(2, 10):
        brute[t] = full_period_min(t)
    print("full-period F(t), t=2..9:", " ".join(str(brute[t]) for t in range(2, 10)))

    certified = {}
    for line in (HERE.joinpath("exact", "fmin_5_56.txt")).read_text().splitlines():
        t, value, pairs = parse_fmin(line)
        if [p for p, _, _ in pairs] != primes_below(t):
            raise ValueError(("prime list", t))
        for p, r, q in pairs:
            if q != cap_modulus(p, t)[1] or not 0 <= r < q:
                raise ValueError(("modulus", t, p))
        n = crt([(r, q) for _, r, q in pairs])
        certify(n, t, value, controls)
        certified[t] = value
    if sorted(certified) != list(range(5, 57)):
        raise ValueError("missing certificate lines")
    for t in range(5, 10):
        if certified[t] != brute[t]:
            raise ValueError(("full-period scan disagrees", t))
    for line in (HERE.joinpath("exact", "brute_2_13.txt")).read_text().splitlines():
        fields = dict(item.split("=") for item in line.split())
        t, value, n = int(fields["t"]), int(fields["F"]), int(fields["first_minimiser"])
        if t >= 5 and value != certified[t]:
            raise ValueError(("saved brute-force log disagrees", t))
        certify(n, t, value, controls)

    for t in range(5, 32):
        if dfs_min(t, certified[t]) != certified[t]:
            raise ValueError(("second search disagrees", t))
    print("second search agrees for t=5..31")
    print("F(t), t=2..56:", " ".join(str(brute[t]) for t in range(2, 5)),
          " ".join(str(certified[t]) for t in range(5, 57)))

    for t in (100, 200, 400, 800, 1600):
        path = HERE.joinpath("search", f"witness_t{t}.txt")
        rows = path.read_text().split()
        if int(rows[0]) != t:
            raise ValueError(("witness header", t))
        value = int(rows[1])
        triples = [tuple(int(v) for v in rows[i:i + 3]) for i in range(2, len(rows), 3)]
        if [p for p, _, _ in triples] != primes_below(t):
            raise ValueError(("witness primes", t))
        for p, r, q in triples:
            if q != cap_modulus(p, t)[1] or not 0 <= r < q:
                raise ValueError(("witness modulus", t, p))
        n = crt([(r, q) for _, r, q in triples])
        certify(n, t, value, controls)
        print(f"t={t}: f(n,t)={value} for an explicit n with {len(str(n))} digits")
    print("negative controls rejected:", controls[0])


def second_search(lo, hi):
    certified = {}
    for line in (HERE.joinpath("exact", "fmin_5_56.txt")).read_text().splitlines():
        t, value, _ = parse_fmin(line)
        certified[t] = value
    for t in range(lo, hi + 1):
        value = dfs_min(t, certified[t])
        if value != certified[t]:
            raise ValueError(("second search disagrees", t))
        print(f"t={t} no assignment with fewer than {value} classes", flush=True)


if __name__ == "__main__":
    import sys
    if len(sys.argv) == 4 and sys.argv[1] == "--second-search":
        second_search(int(sys.argv[2]), int(sys.argv[3]))
    else:
        main()
