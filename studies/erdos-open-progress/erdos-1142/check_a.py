"""Check the claim against the additive CRT transcript, re-derive all endpoints
and use factorial GCDs to verify the hardest recorded inputs."""
import json
from math import factorial, gcd, prod
from pathlib import Path
import sys


def need(ok):
    if not ok:
        raise ValueError('failed')


def unique(pairs):
    out = dict(pairs)
    need(len(out) == len(pairs))
    return out


def reject(token):
    raise ValueError(token)


def integers(z):
    if type(z) is list:
        for v in z:
            integers(v)
    else:
        need(type(z) is int and z >= 0)


def verify(filename):
    data = json.loads(Path(filename).read_bytes(), object_pairs_hook=unique,
                      parse_constant=reject, parse_float=reject)
    need(type(data) is dict and set(data) == set(
        'version first_n first_k through padding extend_to known limit witness totals rows'.split()))
    for entry in data.values():
        integers(entry)
    need((data['version'],data['first_k'],data['first_n'],data['padding']) == (1,1,3,4096))
    table = data['rows']
    need(len(table) == 134 and all(type(v) is list and len(v) == 8 for v in table))
    raw = ''.join(' '.join(map(str, v))+'\n' for v in table).encode('ascii')
    need(raw == Path(__file__).with_name('trace_a.txt').read_bytes())
    need(data['totals'] == [sum(z) for z in list(zip(*table))[3:6]])
    need(data['limit'] == max(v[6] for v in table) == 509)
    primes = [q for q in range(2,510) if all(q%d for d in range(2,q))]
    got = []
    for n in range(3,106):
        if all(n - (1<<k) in primes for k in range(1,(n-1).bit_length())):
            got.append(n)
    need(data['known'] == got)
    M = 1
    expected = 65536+4096
    for h,(j,m,b,count,c,d,p,x) in enumerate(table,16):
        need(h == j and expected == (1<<h)+4096)
        M = prod(q for q in primes if 2 < q <= h+1
                 and len({pow(2,k,q) for k in range(1,q)}) == q-1)
        need(M == m and b % (2*M) == M and b-2*M <= expected < b)
        expected += 1<<h
        need(0 <= d <= c <= count and 0 <= x < count)
        need(b+2*M*(count-1) <= expected < b+2*M*count)
        if not d:
            need(p == x == 0)
            continue
        need(251 < p <= 509 and p in primes)
        n = b+2*M*x
        # Any common factor with (p-1)! contradicts minimality.
        P = prod(n-(1<<k) for k in range(1,h+1))
        need(gcd(P,factorial(p-1)) == 1 and P % p == 0)
    need(data['through'] == expected)
    need(data['extend_to'] == b+2*M*count-1)
    N,k,q,t = data['witness']
    need(q == data['limit'] and N == b+2*M*x and 1 <= k and (1<<k) < N)
    need(t > 1 and N-(1<<k) == q*t)
    for i in range(1,(N-1).bit_length()):
        need(gcd(N-(1<<i),factorial(q-(i==k))) == 1)


if __name__ == '__main__':
    try:
        verify(sys.argv[1])
    except (TypeError, KeyError, ValueError, OverflowError, IndexError):
        print('REJECT', file=sys.stderr)
        sys.exit(1)
    print('PASS')
