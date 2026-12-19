"""Successive CRT lifting, progression strikes, valuation and Fermat proofs."""
from hashlib import sha256
from math import isqrt

START = 10**22 + 10**15
STOP = 10**30
W = 360360


def tau_small(x):
    return sum(1 for a in range(1, x+1) if x % a == 0)


def strike_primes():
    return [v for v in range(17, 2004)
            if all(v % h for h in range(2, isqrt(v)+1))]


def lifts(primes):
    mod, residues = W, [0]
    for p in primes:
        inv = pow(mod, -1, p)
        residues = [r + ((b-r)*inv % p)*mod for r in residues for b in (0, -2)]
        mod *= p
    if len(set(residues)) != 2**len(primes):
        raise RuntimeError('lost a CRT choice')
    return mod, residues


def too_many(m, cap):
    c = 1
    for p in (2, 3, 5, 7, 11, 13):
        if m % p == 0:
            t = 1
            while m % p == 0:
                m //= p
                t += 1
            c *= t
    if m == 1:
        return c > cap
    if 2*c > cap:
        return True
    if 4*c <= cap or pow(2, m-1, m) == 1:
        return False
    return c * (3 if isqrt(m)**2 == m else 4) > cap


def controls():
    checks = [(p*p, 3) for p in strike_primes()[:16]]
    checks += [(k*p, 2*tau_small(k)) for k,p in zip(range(1,17), strike_primes())]
    checks += [(n-k, k+2) for n in (2,3,4,5,6,8,10,12,24) for k in range(1,n)]
    for m, cap in checks:
        if too_many(m, cap) or tau_small(m) > cap:
            raise RuntimeError((m, cap))
    for m in (17*19, 23*29*2, 17**2, 2**4*5**2):
        if not too_many(m, tau_small(m)-1):
            raise RuntimeError('missed positive control')
    return len(checks)


def main():
    print('negative', controls(), flush=True)
    ps = strike_primes()
    M, rows = lifts([p for p in ps if p <= 61])
    shifts = [i for i in range(1,25) if W % i == 0 and 4*tau_small(i) > i+2]
    if START-24 <= (24*ps[-1])**2:
        raise RuntimeError('range')
    plan = [(p, pow(M, -1, p)) for p in ps if p > 61]
    seen = 0
    hits = []
    for r in rows:
        x = START + 1 + (r-START-1) % M
        size = (STOP-x)//M + 1
        seen += size
        flags = bytearray(b'\1') * size
        for p, inv in plan:
            first = -x*inv % p
            zeros = bytes(size//p)
            longer = zeros + b'\0'
            extra = size % p
            for k in shifts:
                j = (first+k*inv) % p
                flags[j::p] = longer if j < extra else zeros
        pos = flags.find(1)
        while pos >= 0:
            hits.append(x + M*pos)
            pos = flags.find(1, pos+1)
    digest = sha256()
    counts = [0]*25
    finalists = []
    for n in sorted(hits):
        digest.update((str(n)+'\n').encode('ascii'))
        for k in shifts:
            if too_many(n-k, k+2):
                counts[k] += 1
                if k >= 6:
                    finalists.append((n,k))
                break
        else:
            raise RuntimeError(('further work needed', n))
    print('modulus', M, 'classes', len(rows), 'integers', seen)
    print('remaining', len(hits), digest.hexdigest())
    print('first_refutations_on_list', counts)
    print('late', sorted(finalists, key=lambda nk:-nk[1])[:20])


if __name__ == '__main__':
    main()
