"""Float sanity check (solver side) that the constraint families used by the SDP certificates hold for genuine
projectors: Gamma_{a,b} = Re(x_a x_b w_ab x_{ab}), x_a = Tr(rho sigma_a), rho = P/K  (MNH moment matrix).
Checks: G1 = Gamma PSD; row sums sum_b Gamma_{a,b} = (2^n/K) x_a^2 (=> RS rows); also G2,G3,G4 families."""
import numpy as np
from paulis import rand_proj, labels, pauli, mult
rng = np.random.default_rng(2026)
for n, K in [(2, 1), (2, 2), (3, 1), (3, 2), (3, 3), (4, 1), (4, 3)]:
    worst = {}; rs = 0
    for trial in range(4):
        P = rand_proj(n, K, rng); rho = P / K; L = labels(n); idx = {l: i for i, l in enumerate(L)}
        x = np.array([np.trace(rho @ pauli(l)).real for l in L]); N = 4 ** n
        G = np.zeros((N, N)); BM = np.zeros_like(G)
        for a in L:
            for b in L:
                c, w = mult(a, b); G[idx[a], idx[b]] = (x[idx[a]] * x[idx[b]] * w * x[idx[c]]).real; BM[idx[a], idx[b]] = x[idx[c]] ** 2
        D = np.diag(x ** 2); I = np.eye(N); r = 2 ** n / K
        rs = max(rs, np.abs(G.sum(1) - r * x ** 2).max())
        for k, M in {'G1': G, 'G2': BM - G, 'G3': r * D - G, 'G4': r * (I - D) - BM + G}.items():
            worst[k] = min(worst.get(k, 9), np.linalg.eigvalsh(M).min())
    print(n, K, 'max rowsum err %.1e' % rs, {k: '%.1e' % v for k, v in worst.items()})
