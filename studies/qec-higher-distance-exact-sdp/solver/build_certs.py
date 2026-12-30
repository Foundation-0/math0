import json, gzip, os, sys
from fractions import Fraction as Fr
sys.path.insert(0, os.path.abspath('..'))
import verify_qec_higher_distance as V
from gen_lp import farkas, feasible_point
OUT = os.path.abspath('../certificates'); os.makedirs(OUT, exist_ok=True)
S = lambda x: str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"
RIG = 'Rigby-Olivier-Jarvis, PRA 100, 062303 (2019) [arXiv:1907.04537], Table III'
MNH = 'Munne-Nemec-Huber, arXiv:2408.10323v2, Sec. 9 / Observation 25'
P = [  # regime, q, n, K, d, method, novelty, lower, published_upper, note
 ('A',2,4,1,3,'lp','N0','none (K_max(4,3)_2 = 0)','LP+shadow (Rains 1999); MNH Example 11','pure ((4,1,3))_2 refuted by LP+shadow; MNH Ex.11 / footnote 10 state this is known'),
 ('A',2,5,3,3,'lp','N0','2: [[5,1,3]]','2 (LP; Laflamme et al./Rains)','classical control'),
 ('A',2,6,3,3,'lp','N0','2: [[6,1,3]]','2 ('+RIG+', verbatim row n=6)','classical control'),
 ('A',2,7,4,3,'lp','N0','2: Steane [[7,1,3]]','3 ('+RIG+', verbatim row n=7: "2-3")','((7,3,3))_2 is NOT refuted by LP or by our Terwilliger SDP (float c*~0); stays open'),
 ('A',2,8,10,3,'lp','N0','8: [[8,3,3]]','9 (LP), 8 (MNH SDP)','LP control at n=8'),
 ('A', 2, 8, 9, 3, 'sdp', 'N0', '8: [[8,3,3]]', '8 (Angles Munne and Huber, arXiv:2603.19901, Table 4.1)', 'Rational G1 reproof. Exact algebraic certificates already in arXiv:2603.19901, Sec. 4.2.'),
 ('A', 2, 9, 14, 3, 'lp', 'N0', '12: Yu-Chen-Lai-Oh ((9,12,3))', '13 (LP)', '((9,13,3))_2 not refuted by our Terwilliger SDP (float c*~0)'),
 ('A', 2, 10, 25, 3, 'lp', 'N0', '24: Yu-Chen-Oh ((10,24,3))', '24 (Rigby-Olivier-Jarvis, PRA 100, 062303 (2019) [arXiv:1907.04537], Table III, verbatim row n=10)', 'LP tight'),
 ('A', 2, 11, 54, 3, 'lp', 'N0', '32', '42 (Angles Munne and Huber, arXiv:2603.19901, Table 4.1), LP 53', 'Historical LP threshold only'),
 ('B',2,6,2,4,'lp','N0','1: hexacode state [[6,0,4]]','1 (LP)','classical control'),
 ('B',2,7,1,4,'sdp','N0','none','no ((7,1,4))_2: Huber-Guhne-Siewert PRL 118, 200502 (2017); MNH Sec. 9.1 + App. B certificate','LP+shadow+purity is FEASIBLE (exact witness attached): SDP genuinely needed; result itself known'),
 ('B',2,7,2,4,'lp','N0','none','LP','LP refutes K=2 directly'),
 ('B',2,10,6,4,'lp','N0','4: [[10,2,4]]','5 (LP) / 4 (MNH)','LP control'),
 ('B', 2, 10, 5, 4, 'sdp', 'N0', '4: [[10,2,4]]', '4 (Angles Munne and Huber, arXiv:2603.19901, Table 4.1)', 'Rational G1 reproof. Exact algebraic certificates already in arXiv:2603.19901, Sec. 4.2.'),
 ('B',2,11,8,4,'lp','N0','4: [[11,2,4]]','7 ('+RIG+', verbatim row n=11: "4-7")','((11,7,4))_2 not refuted by our Terwilliger SDP (float)'),
 ('B',2,12,3,5,'lp','N0','2: [[12,1,5]] (codetables.de)','2 (LP)','d=5 control'),
 ('C',3,3,4,2,'lp','N0','3: [[3,1,2]]_3','3 (quantum Singleton, Rains 1999 nonbinary)','odd length qutrit d=2: LP = Singleton, no odd-n gap (unlike q=2)'),
 ('C',3,5,28,2,'lp','N0','27: [[5,3,2]]_3','27 (quantum Singleton)','odd length qutrit d=2: LP = Singleton'),
 ('C',3,4,2,3,'lp','N0','1: AME(4,3) [[4,0,3]]_3','1 (Singleton)','AME(4,3) control'),
 ('C',3,5,4,3,'lp','N0','3: [[5,1,3]]_3','3 (Singleton)','qutrit QMDS control'),
 ('C', 3, 6, 10, 3, 'lp', 'N0', '9: [[6,2,3]]_3', '9 (Singleton; Huber-Grassl 2020 Table 2 lists [[6,2,3]]_3)', 'qutrit QMDS control'),
 ('C', 3, 7, 2, 4, 'lp', 'N0', '1 not established here', '<=1 by LP+shadow (Singleton gives 3)', 'Conservative N0. Huber-Grassl Table 2 covers QMDS families only.'),
 ('C', 3, 9, 16, 4, 'lp', 'N0', 'not established here', '<=15 by LP+shadow (Singleton gives 27)', 'Conservative N0. Huber-Grassl Table 2 covers QMDS families only.'),
]
written = []
for reg, q, n, K, d, meth, nov, low, up, note in P:
    cert = {'id': f'{reg}_q{q}_n{n}_K{K}_d{d}_{meth}', 'regime': reg, 'q': q, 'n': n, 'K': K, 'd': d,
            'claim': 'no ((%d,%d,%d))_%d quantum code exists' % (n, K, d, q),
            'implies': ('K_max(n=%d,d=%d)_%d <= %d (every K-dim subspace of a distance-d code satisfies Knill-Laflamme, so a code of dim > %d contains a ((%d,%d,%d)) subcode)' % (n, d, q, K - 1, K, n, K, d)) if K > 1 else
                       ('no pure %d-qudit state with all %d-body marginals maximally mixed (((n,1,d)) codes are pure by definition); says nothing about K >= 2' % (n, d - 1)),
            'novelty': nov, 'novelty_note': note, 'best_known_lower': low, 'published_upper': up}
    if meth == 'lp':
        y = farkas(n, K, d, q)
        if y is None:
            print('NO FARKAS', n, K, d, q); continue
        rows = V.lp_rows(n, K, d, q)
        tot = [Fr(0)] * (n + 1)
        for nm, v in y.items():
            for i in range(n + 1): tot[i] += v * rows[nm][1][i]
        cert['method'] = 'lp_farkas'
        cert['lp'] = {'multipliers': {k: S(v) for k, v in sorted(y.items())}, 'combination': [S(x) for x in tot]}
    else:
        raw = json.load(open(f'sdpraw_{n}_{K}_{d}.json'))
        cert['method'] = 'sdp_terwilliger'
        cert['sdp'] = {'blocks_used': raw['blocks_used'], 'c': raw['c'], 'blocks': raw['blocks'], 'nu': raw['nu']}
        A = feasible_point(n, K, d, q)
        cert['lp_witness'] = [S(a) for a in A]
    cert['payload_sha256'] = V.payload_digest(cert)
    data = json.dumps(cert, sort_keys=True, separators=(',', ':')).encode()
    if meth == 'sdp':
        fn = os.path.join(OUT, cert['id'] + '.json.gz')
        open(fn, 'wb').write(gzip.compress(data, compresslevel=9, mtime=0))
    else:
        fn = os.path.join(OUT, cert['id'] + '.json')
        open(fn, 'wb').write(json.dumps(cert, sort_keys=True, indent=1).encode())
    written.append(fn)
print(len(written), 'certificates written')
