"""First record checker for Erdos #1056 tuples (Python, exact integers, no floats, no assert).
Method: trial-division primality; factorial residues n! mod p computed in one forward pass
per modulus; tuple PASS iff all factorial residues equal and nonzero. Family lines use the
exact big integer q! - 1 for divisibility."""
import sys, math

def prime_trial(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True

def factorial_residues(p, wanted):
    """Return {n: n! mod p} for n in wanted (all >= 0)."""
    out, top, f, n = {}, max(wanted), 1 % p, 0
    want = set(wanted)
    if 0 in want:
        out[0] = f
    while n < top:
        n += 1
        f = f * n % p
        if n in want:
            out[n] = f
    return out

def check_tuple(p, idx):
    if not prime_trial(p) or len(idx) < 2:
        return False
    if any(idx[i] >= idx[i + 1] for i in range(len(idx) - 1)):
        return False
    if idx[0] < 0 or idx[-1] >= p:
        return False
    r = factorial_residues(p, idx)
    v = r[idx[0]]
    return v != 0 and all(r[i] == v for i in idx)

def check_family(q, p):
    if q < 3 or q % 2 == 0 or not prime_trial(p):
        return False
    if (math.factorial(q) - 1) % p != 0 or p in (q + 2, 2 * q + 1):
        return False
    s = sorted({0, 1, q, p - 1 - q, p - 2})
    return len(s) == 5 and check_tuple(p, s)

def main(path):
    verdicts = []
    with open(path) as handle:
        lines = handle.read().splitlines()
    for no, line in enumerate(lines, 1):
        t = line.split()
        if not t or t[0].startswith('#'):
            continue
        kind = t[0]
        if kind == 'W':
            ok = check_tuple(int(t[1]), [int(x) for x in t[2:]])
        elif kind == 'N':
            ok = check_tuple(int(t[2]), [int(x) for x in t[3:]])
        elif kind == 'F':
            ok = check_family(int(t[1]), int(t[2]))
        elif kind == 'G':
            ok = check_family(int(t[2]), int(t[3]))
        else:
            ok = False
        verdicts.append((no, kind, 'PASS' if ok else 'FAIL'))
    for v in verdicts:
        print('%d %s %s' % v)
    good = sum(1 for _, k, r in verdicts if (k in 'WF') == (r == 'PASS'))
    neg = [v for v in verdicts if v[1] in 'NG']
    negok = sum(1 for v in neg if v[2] == 'FAIL')
    print('SUMMARY expected_matches=%d/%d negative_controls=%d/%d' % (good, len(verdicts), negok, len(neg)))
    return 0 if good == len(verdicts) else 1

if __name__ == '__main__':
    sys.exit(main(sys.argv[1]))
