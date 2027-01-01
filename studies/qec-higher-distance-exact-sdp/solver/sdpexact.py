"""Compact exactification of a float Terwilliger dual: round Y and nu to dyadic rationals, then cancel the residual
exactly using a pivoted subset of single symmetric Y-entry directions + equality-row multipliers (flint exact rref)."""
import sys, json, gzip, time
import numpy as np, scipy.linalg as sla, flint
from fractions import Fraction as Fr
from sdp3 import solve_dual, ldl_psd, KEY0


def F2q(x):
    return flint.fmpq(x.numerator, x.denominator)


def q2F(x):
    return Fr(int(x.p), int(x.q))


def exactify_sparse(n, K, sol, den=2 ** 46):
    keys = sol['keys']; kid = {k: i for i, k in enumerate(keys)}; m = len(keys); k0 = kid[KEY0]
    rat = lambda x: Fr(round(x * den), den)
    Yb = []
    for (lab, sz, E, s, Yv) in sol['Y']:
        sr = [Fr(float(x)).limit_denominator(10 ** 9) for x in s]
        Yq = [[rat((Yv[r, c] + Yv[c, r]) / 2) for c in range(sz)] for r in range(sz)]
        Yb.append([lab, sz, E, [[sr[r] * Yq[r][c] * sr[c] for c in range(sz)] for r in range(sz)], sr])
    nu = []
    for (kind, name, dct, sc, u) in sol['nu']:
        qv = rat(float(u) / sc)
        if kind == 'ge' and qv < 0:
            qv = Fr(0)
        nu.append([kind, name, dct, qv])

    def residual():
        v = [Fr(0)] * m
        for lab, sz, E, Y, sr in Yb:
            for (r, c), dct in E.items():
                y = Y[r][c]
                if y:
                    for key, val in dct.items():
                        v[kid[key]] += y * val
        for kind, name, dct, qv in nu:
            if qv:
                for key, val in dct.items():
                    v[kid[key]] += qv * val
        return v
    v = residual()
    rows = [k for k in range(m) if k != k0]
    cols, dirs = [], []
    for bi, (lab, sz, E, Y, sr) in enumerate(Yb):
        for r in range(sz):
            for c in range(r, sz):
                vec = {}
                for (rr, cc) in {(r, c), (c, r)}:
                    for key, val in E[(rr, cc)].items():
                        vec[kid[key]] = vec.get(kid[key], Fr(0)) + val * sr[r] * sr[c]
                if any(vec.get(k, 0) for k in rows):
                    cols.append(vec); dirs.append(('Y', bi, r, c))
    for ei, (kind, name, dct, qv) in enumerate(nu):
        if kind == 'eq':
            vec = {}
            for key, val in dct.items():
                vec[kid[key]] = vec.get(kid[key], Fr(0)) + val
            cols.append(vec); dirs.append(('nu', ei))
    Af = np.array([[float(col.get(k, 0)) for col in cols] for k in rows])
    cn = np.linalg.norm(Af, axis=0); cn[cn == 0] = 1
    _, R, piv = sla.qr(Af / cn, pivoting=True, mode='economic')
    dg = np.abs(np.diag(R)); rank = int((dg > dg[0] * 1e-10).sum())
    sel = list(piv[:rank])
    M = flint.fmpq_mat(len(rows), rank + 1)
    for a, k in enumerate(rows):
        for b, j in enumerate(sel):
            x = cols[j].get(k, 0)
            if x:
                M[a, b] = F2q(Fr(x))
        M[a, rank] = F2q(-v[k])
    Rr, rk = M.rref()
    x = [Fr(0)] * rank
    for a in range(rk):
        lead = next(b for b in range(rank + 1) if Rr[a, b] != 0)
        if lead == rank:
            raise ValueError('inconsistent residual system')
        x[lead] = q2F(Rr[a, rank])
    for b, j in enumerate(sel):
        if x[b] == 0:
            continue
        d = dirs[j]
        if d[0] == 'Y':
            _, bi, r, c = d
            dlt = x[b] * Yb[bi][4][r] * Yb[bi][4][c]
            Yb[bi][3][r][c] += dlt
            if r != c:
                Yb[bi][3][c][r] += dlt
        else:
            nu[d[1]][3] += x[b]
    v2 = residual()
    if any(v2[k] != 0 for k in rows):
        raise ValueError('projection failed')
    return Yb, nu, v2[k0]


if __name__ == '__main__':
    n, K, d = map(int, sys.argv[1:4])
    for use in (('G1',), ('G1', 'G2'), ('G1', 'G2', 'G3', 'G4')):
        t0 = time.time()
        info, sol = solve_dual(n, K, d, use, True)
        if info['c'] is None or info['c'] >= 0:
            print(n, K, d, use, 'not refuted', info); continue
        try:
            Yb, nu, c = exactify_sparse(n, K, sol)
        except Exception as e:
            print(n, K, d, use, 'exact fail', e); continue
        ok = all(ldl_psd(Y)[0] for lab, sz, E, Y, sr in Yb) and all(qv >= 0 for kind, nm, qv in [(a, b, q) for a, b, _, q in nu] if kind == 'ge') and c < 0
        print(n, K, d, use, f"c*={info['c']:.3e} t={info.get('t')} exact_c={float(c):.3e} ok={ok} [{time.time()-t0:.0f}s]", flush=True)
        if ok:
            S = lambda x: f"{x.numerator}/{x.denominator}" if x.denominator != 1 else str(x.numerator)
            out = {'blocks_used': list(use), 'c': S(c),
                   'blocks': [{'which': lab[0], 'a': lab[1], 'k': lab[2], 'Y': [[S(x) for x in row] for row in Y]}
                              for lab, sz, E, Y, sr in Yb if any(x != 0 for row in Y for x in row)],
                   'nu': {nm: S(qv) for kind, nm, dct, qv in nu if qv != 0}}
            json.dump(out, open(f'sdpraw_{n}_{K}_{d}.json', 'w'), separators=(',', ':'))
            break
