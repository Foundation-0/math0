#!/usr/bin/env python3
"""CANDIDATE mutation suite (pure stdlib, no assert, no floats in arithmetic).

Three attack classes, every mutant must be KILLED (rejected / detected):
  semantic  : certificate content mutated and the payload digest RE-SEALED, so only the mathematical checks
              (LP duality, PSD, dual identity, witness feasibility, claim binding) can reject it;
  manifest  : content mutated WITHOUT resealing (digest binding);
  kernel    : the verifier's own exact kernels are monkey-patched with plausible bugs (wrong Krawtchouk weight,
              wrong shadow weight, LDL that ignores negative pivots, ...); the mutant is killed iff a fixed test
              battery (identities, positive controls, genuine certificates, canonical bad certificates) notices.
"""
import copy
import importlib.util
import os
import sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
_spec = importlib.util.spec_from_file_location('qecverify', os.path.join(HERE, 'verify_qec_higher_distance.py'))
V = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(V)

CACHED = ('iset', 'tblocks', 'block_coeffs', 'block_entry_map', 'sdp_rows')


def clear_caches():
    for name in CACHED:
        getattr(V, name).cache_clear()


def S(x):
    return str(x.numerator) if x.denominator == 1 else '%d/%d' % (x.numerator, x.denominator)


def reseal(c):
    c['payload_sha256'] = V.payload_digest(c)
    return c


def accepted(cert):
    try:
        V.verify_cert(cert)
        return True
    except (V.Reject, KeyError, TypeError, ValueError, AttributeError, IndexError):
        return False


def recompute_combination(c):
    rows = V.lp_rows(c['n'], c['K'], c['d'], c['q'])
    tot = [Fraction(0)] * (c['n'] + 1)
    for name, val in c['lp']['multipliers'].items():
        if name in rows:
            for i in range(c['n'] + 1):
                tot[i] += V.frac(val) * rows[name][1][i]
    c['lp']['combination'] = [S(x) for x in tot]


def set_claim(c):
    c['claim'] = 'no ((%d,%d,%d))_%d quantum code exists' % (c['n'], c['K'], c['d'], c['q'])


# ------------------------------------------------------------------------------------- LP mutations
def lp_mutants(c):
    out = []
    ge = sorted(k for k in c['lp']['multipliers'] if k[:2] in ('SH', 'BA'))
    eqs = sorted(k for k in c['lp']['multipliers'] if k[:2] in ('KL', 'PS', 'PU'))
    some = sorted(c['lp']['multipliers'])[0]

    def m_k_down(x):        # K -> K-1 : LP is feasible there, so NO Farkas certificate can exist
        x['K'] -= 1; set_claim(x); recompute_combination(x)
    out.append(('semantic', 'K->K-1 (claim+combination recomputed)', m_k_down))

    def m_d_down(x):
        x['d'] -= 1; set_claim(x); recompute_combination(x)
    out.append(('semantic', 'd->d-1 (claim+combination recomputed)', m_d_down))

    if x_q_ok(c):
        def m_q(x):
            x['q'] = 3; set_claim(x); recompute_combination(x)
        out.append(('semantic', 'q 2->3 (claim+combination recomputed)', m_q))
    if ge:
        def m_neg(x, g=ge[0]):
            x['lp']['multipliers'][g] = S(-V.frac(x['lp']['multipliers'][g])); recompute_combination(x)
        out.append(('semantic', 'negate inequality multiplier %s' % ge[0], m_neg))
    if eqs:
        def m_eqflip(x, g=eqs[0]):
            x['lp']['multipliers'][g] = S(-V.frac(x['lp']['multipliers'][g]))
        out.append(('semantic', 'flip equality multiplier %s (stale combination)' % eqs[0], m_eqflip))

    def m_eps(x, g=some):
        x['lp']['multipliers'][g] = S(V.frac(x['lp']['multipliers'][g]) + Fraction(1, 10 ** 9))
    out.append(('semantic', 'perturb multiplier %s by 1e-9 (stale combination)' % some, m_eps))

    def m_float(x, g=some):
        x['lp']['multipliers'][g] = '0.5'
    out.append(('semantic', 'decimal-point literal in multiplier', m_float))

    def m_rename(x, g=some):
        x['lp']['multipliers']['ZZ99'] = x['lp']['multipliers'].pop(g)
    out.append(('semantic', 'rename row to nonexistent', m_rename))

    def m_comb(x):
        x['lp']['combination'][0] = '1'
    out.append(('semantic', 'stated constant term made positive', m_comb))

    def m_claim(x):
        x['claim'] = x['claim'].replace('no ', 'no general ')
    out.append(('semantic', 'claim text altered', m_claim))

    def m_nov(x):
        x['novelty'] = 'N3'
    out.append(('semantic', 'invalid novelty tag', m_nov))

    def m_zero(x, g=some):
        x['lp']['multipliers'][g] = '0'
    out.append(('semantic', 'explicit zero multiplier', m_zero))

    def m_manifest(x, g=some):
        x['lp']['multipliers'][g] = S(2 * V.frac(x['lp']['multipliers'][g]))
    out.append(('manifest', 'double a multiplier without resealing', m_manifest))
    return out


def x_q_ok(c):
    return c['q'] == 2


# ------------------------------------------------------------------------------------- SDP mutations
def first_nonzero_offdiag(c):
    n, K = c['n'], c['K']
    for bi, b in enumerate(c['sdp']['blocks']):
        sz, E = V.block_entry_map(n, K, b['which'], b['a'], b['k'])
        for r in range(sz):
            for cc in range(r + 1, sz):
                if E[(r, cc)]:
                    return bi, r, cc
    return None


def sdp_mutants(c):
    out = []

    def m_diag(x):
        b = x['sdp']['blocks'][0]; b['Y'][0][0] = S(-V.frac(b['Y'][0][0]) - 1)
    out.append(('semantic', 'make Y[0][0] negative', m_diag))
    loc = first_nonzero_offdiag(c)

    def m_off(x, loc=loc):
        bi, r, cc = loc; Y = x['sdp']['blocks'][bi]['Y']
        v = S(V.frac(Y[r][cc]) + Fraction(1, 2 ** 70)); Y[r][cc] = v; Y[cc][r] = v
    out.append(('semantic', 'perturb symmetric off-diagonal entry by 2^-70', m_off))

    def m_asym(x, loc=loc):
        bi, r, cc = loc; Y = x['sdp']['blocks'][bi]['Y']; Y[r][cc] = S(V.frac(Y[r][cc]) + 1)
    out.append(('semantic', 'break symmetry of one Y block', m_asym))

    def m_k(x):
        x['K'] -= 1; set_claim(x)
    out.append(('semantic', 'K->K-1 (a genuine code exists there)', m_k))

    def m_drop(x):
        x['sdp']['blocks'].pop()
    out.append(('semantic', 'drop last PSD block', m_drop))

    def m_nu(x):
        g = sorted(k for k in x['sdp']['nu'] if k.startswith('SH') or k.startswith('A') or k.startswith('BA'))[0]
        x['sdp']['nu'][g] = S(-V.frac(x['sdp']['nu'][g]))
    out.append(('semantic', 'negate an inequality multiplier', m_nu))

    def m_c(x):
        x['sdp']['c'] = S(V.frac(x['sdp']['c']) / 2)
    out.append(('semantic', 'stated dual objective altered', m_c))

    def m_lbl(x):
        x['sdp']['blocks'][0]['a'] = x['n'] + 5
    out.append(('semantic', 'invalid block label', m_lbl))

    def m_which(x):
        x['sdp']['blocks'][0]['which'] = 'G2'
    out.append(('semantic', 'block family G1 -> G2', m_which))

    def m_wit_drop(x):
        x.pop('lp_witness')
    if 'lp_witness' in c:
        out.append(('semantic', 'remove LP-feasible witness from SDP-over-LP claim', m_wit_drop))

    def m_wit(x):
        x['lp_witness'][-1] = S(V.frac(x['lp_witness'][-1]) + 1)
    out.append(('semantic', 'corrupt LP-feasible witness', m_wit))

    def m_float(x):
        x['sdp']['blocks'][0]['Y'][0][0] = '1e-3'
    out.append(('semantic', 'scientific-notation literal in Y', m_float))

    def m_dup(x):
        x['sdp']['blocks'].append(copy.deepcopy(x['sdp']['blocks'][0]))
    out.append(('semantic', 'duplicate a block', m_dup))

    def m_nuname(x):
        x['sdp']['nu']['RS99'] = '1'
    out.append(('semantic', 'unknown row multiplier', m_nuname))

    def m_manifest(x):
        b = x['sdp']['blocks'][-1]; b['Y'][0][0] = S(V.frac(b['Y'][0][0]) * 2)
    out.append(('manifest', 'scale Y entry without resealing', m_manifest))
    return out


# ------------------------------------------------------------------------------------- kernel mutants
def battery(certs, controls):
    """Fixed test battery -> tuple of outcomes; must equal the baseline under the genuine kernels."""
    clear_caches()
    res = []
    try:
        V.identity_checks(); res.append('id:ok')
    except V.Reject:
        res.append('id:fail')
    for ctrl in controls:
        try:
            V.check_control(ctrl); res.append('ctrl:ok')
        except (V.Reject, ValueError, ZeroDivisionError):
            res.append('ctrl:fail')
    for c in certs:
        res.append('cert:%s' % accepted(c))
    for c in certs:            # canonical bad certificates (must stay rejected)
        x = copy.deepcopy(c)
        if x['method'] == 'sdp_terwilliger':
            b = x['sdp']['blocks'][0]; b['Y'][0][0] = S(-V.frac(b['Y'][0][0]) - 1)
        else:
            x['K'] -= 1; set_claim(x); recompute_combination(x)
        reseal(x)
        res.append('bad:%s' % accepted(x))
    try:
        V.frac('0.5'); res.append('frac:accepts-float')
    except V.Reject:
        res.append('frac:rejects-float')
    clear_caches()
    return tuple(res)


def kernel_mutants():
    K = []
    orig = {name: getattr(V, name) for name in ('kraw', 'shadow_coef', 'ldl_psd', 'gamma', 'alpha', 'canon',
                                                 'lp_rows', 'frac', 'terms', 'beta', 'payload_digest')}
    comb = V.comb

    def kraw_bad(j, i, n, Q):
        return sum((-1) ** s * (Q - 2) ** (j - s) * comb(i, s) * comb(n - i, j - s) for s in range(j + 1))
    K.append(('Krawtchouk weight (Q-1) -> (Q-2)', 'kraw', kraw_bad))

    def kraw_sign(j, i, n, Q):
        return sum((Q - 1) ** (j - s) * comb(i, s) * comb(n - i, j - s) for s in range(j + 1))
    K.append(('Krawtchouk alternating sign dropped', 'kraw', kraw_sign))

    def shadow_bad(j, i, n, q):
        return sum(comb(i, s) * (-1) ** (i - s) * comb(n - i, j - s) * (q + 2) ** (j - s) * (q - 1) ** (n - i - j + s)
                   for s in range(max(0, i + j - n), min(i, j) + 1))
    K.append(('shadow weight (q+1) -> (q+2)', 'shadow_coef', shadow_bad))

    def shadow_sign(j, i, n, q):
        return abs(orig['shadow_coef'](j, i, n, q))
    K.append(('shadow coefficients made nonnegative', 'shadow_coef', shadow_sign))

    def ldl_bad(M):
        return True, [Fraction(0)] * len(M)
    K.append(('LDL check accepts everything', 'ldl_psd', ldl_bad))

    def ldl_abs(M):
        return orig['ldl_psd']([[abs(v) for v in row] for row in M])
    K.append(('LDL on entrywise |M|', 'ldl_psd', ldl_abs))

    def gamma_bad(n, i, j, t, p, q=4):
        return orig['gamma'](n, i, j, t, p, q) + (1 if t == p == 1 else 0)
    K.append(('Terwilliger gamma off by one at t=p=1', 'gamma', gamma_bad))

    def alpha_bad(n, i, j, t, p, a, k, q=4):
        return -orig['alpha'](n, i, j, t, p, a, k, q) if a == 1 else orig['alpha'](n, i, j, t, p, a, k, q)
    K.append(('block coefficient alpha sign flip for a=1', 'alpha', alpha_bad))

    def beta_bad(m, t, i, j, k):
        return orig['beta'](m, t, i, j, k) * (2 if k == 0 else 1)
    K.append(('beta doubled for k=0', 'beta', beta_bad))

    def canon_bad(v):
        i, j, t, p = v
        return (i, j, i + j - t - p, t - p)
    K.append(('canonical orbit key not symmetrised', 'canon', canon_bad))

    def rows_bad(n, Kd, d, q):
        r = orig['lp_rows'](n, Kd, d, q)
        return {k: ((('ge',) + v[1:]) if k.startswith('KL') else v) for k, v in r.items()}
    K.append(('Knill-Laflamme equalities weakened to >=', 'lp_rows', rows_bad))

    def rows_k2(n, Kd, d, q):
        N = q ** n
        r = orig['lp_rows'](n, Kd, d, q)
        for j in range(n + 1):
            nm = ('KL%d' if j < d else ('PS%d' if Kd == 1 else 'BA%d')) % j
            r[nm] = (r[nm][0], [Kd * Kd * V.kraw(j, i, n, q * q) - (N if i == j else 0) for i in range(n + 1)])
        return r
    K.append(('MacWilliams normalisation K -> K^2', 'lp_rows', rows_k2))

    def rows_noshadow(n, Kd, d, q):
        r = orig['lp_rows'](n, Kd, d, q)
        return {k: v for k, v in r.items() if not k.startswith('SH')}
    K.append(('Rains shadow rows silently dropped', 'lp_rows', rows_noshadow))

    def frac_bad(s):
        if isinstance(s, str) and '.' in s:
            return Fraction(s)
        return orig['frac'](s)
    K.append(('parser accepts decimal literals', 'frac', frac_bad))

    def terms_bad(n, v, which, Kd):
        out = orig['terms'](n, v, which, Kd)
        return [(x, -c) for x, c in out] if which == 'G1' and v[0] == v[1] == 1 else out
    K.append(('G1 block sign flipped on i=j=1 coordinates', 'terms', terms_bad))
    return K, orig


def main():
    certs = []
    for f in V.cert_files():
        if f != 'positive_controls.json':
            certs.append(V.load_cert(os.path.join(V.CERT_DIR, f)))
    controls = V.load_cert(os.path.join(V.CERT_DIR, 'positive_controls.json'))['controls']
    # controls with brute force over q^(2n) are the slow part; keep the battery on the small ones
    small = [c for c in controls if c['q'] ** (2 * c['n']) <= 4 ** 7]
    total = killed = 0
    survivors = []
    per_class = {}
    print('CANDIDATE mutation suite')
    for c in certs:
        if not accepted(c):
            print('BASELINE FAILURE', c['id'])
            return 1
        muts = lp_mutants(c) if c['method'] == 'lp_farkas' else sdp_mutants(c)
        for cls, desc, fn in muts:
            x = copy.deepcopy(c)
            fn(x)
            if cls == 'semantic':
                reseal(x)
            ok = accepted(x)
            total += 1
            per_class[cls] = per_class.get(cls, 0) + 1
            if ok:
                survivors.append((c['id'], desc))
            else:
                killed += 1
    base = battery(certs, small)
    kms, orig = kernel_mutants()
    for desc, name, fn in kms:
        setattr(V, name, fn)
        try:
            out = battery(certs, small)
        except (V.Reject, KeyError, TypeError, ValueError, ZeroDivisionError, IndexError):
            out = ('crashed',)
        setattr(V, name, orig[name])
        clear_caches()
        total += 1
        per_class['kernel'] = per_class.get('kernel', 0) + 1
        if out == base:
            survivors.append(('kernel', desc))
        else:
            killed += 1
    if battery(certs, small) != base:
        print('kernel restore failed')
        return 1
    for cls in sorted(per_class):
        print('class %-9s mutants: %d' % (cls, per_class[cls]))
    for s in survivors:
        print('SURVIVOR', s)
    print('mutants: %d ; killed: %d ; survivors: %d ; kill rate: %s' % (
        total, killed, len(survivors), '100%' if not survivors else '%d/%d' % (killed, total)))
    return 0 if not survivors and total == 302 else 1


if __name__ == '__main__':
    sys.exit(main())
