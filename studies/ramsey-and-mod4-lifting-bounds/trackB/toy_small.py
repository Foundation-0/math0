"""Find a tiny instance (a=b=c=2) with binary terms D, integer target T = F + 2*beta0, such that
b(D) is not in b+imJ-lift and mu_1(D) = 2 (all 3 nonzero p excluded). Emits the instance plus one
dual certificate lambda per parity pattern of p (incl. p = 0) for the Lean file."""
import itertools, random, json
n = 2; N = 8
def idx(i, j, k): return (i*2+j)*2+k
rng = random.Random(5)
def solve():
    for trial in range(100000):
        R = rng.choice([1, 2])
        terms = [tuple([rng.randrange(2) for _ in range(2)] for _ in range(3)) for _ in range(R)]
        if any(not any(f) for t in terms for f in t): continue
        F = [0]*N
        for u, v, w in terms:
            for i, j, k in itertools.product(range(2), repeat=3): F[idx(i, j, k)] += u[i]*v[j]*w[k]
        beta0 = [rng.randrange(2) for _ in range(N)]
        T = [F[x] - 2*beta0[x] for x in range(N)]     # F - T = 2 beta0
        cols = []
        for u, v, w in terms:
            for i in range(2): cols.append([v[j]*w[k] if ii == i else 0 for ii in range(2) for j in range(2) for k in range(2)])
            for j in range(2): cols.append([u[i]*w[k] if jj == j else 0 for i in range(2) for jj in range(2) for k in range(2)])
            for k in range(2): cols.append([u[i]*v[j] if kk == k else 0 for i in range(2) for j in range(2) for kk in range(2)])
        # enumerate all lambda in F2^8 (256): kernel of J^T and certificates
        ker = [lam for lam in range(256) if all(sum((lam >> x & 1)*col[x] for x in range(N)) % 2 == 0 for col in cols)]
        cert = {}
        for pp in range(4):
            for lam in ker:
                if sum((lam >> x & 1)*beta0[x] for x in range(N)) % 2 != 1: continue
                if all(sum((pp >> i & 1)*(lam >> idx(i, j, k) & 1) for i in range(2)) % 2 == 0 for j in range(2) for k in range(2)):
                    cert[pp] = lam; break
        if len(cert) == 4:
            return terms, T, beta0, cert
terms, T, beta0, cert = solve()
print(json.dumps({'terms': terms, 'T': T, 'beta0': beta0, 'cert': cert}))
with open('toy_small.json', 'w') as fh:
    json.dump({'terms': terms, 'T': T, 'beta0': beta0, 'cert': {str(k): v for k, v in cert.items()}}, fh)
