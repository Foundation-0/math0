"""Verify the extension using Sonny's MPFR endpoints and integer enclosures."""
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from runpy import run_path
import re

ROOT = Path(__file__).resolve().parent
PARENT = ROOT / 'cert_90a_ub.json'
MPFR = '45d294745d4eaaec9e7daa24a2542cac66573480acd71cc24b0b8183f1e0a10b'


def require(test, message):
    if not test:
        raise ValueError(message)


def exponential(x, k):
    term = value = F(1)
    for j in range(1, k+1):
        term *= x/j
        value += term
    return value + term*x/(k+1)/(1-x/(k+2))


def tail(c):
    d = F(c['delta_tail_num'], c['delta_tail_den'])
    n = c['pi_P1']
    require(0 < d < 1 and n == 664579, "tail domain")
    require(exponential(F(519, 200), 24) < F(6703, 500), "log log N")
    require(exponential(F(6703, 500), 64) < n, "log N")
    require(F(6703, 500) + F(519, 200) - 1 > 15 + F(1, n), "prime bound")
    require(F(7001, 1000)/(1-d) < 30, "cubic growth")
    exponent = F(3001, 15000)/(1-d)
    require(exponent < 1, "quadratic growth")
    require(1/(4*d*(1-d)*225*n*(1-exponent)) < F(1, 50000000), "tail budget")


def majorant(c, rows, law, base):
    """Upper bound for 4cM/(27 delta^2 225 (30-7.001c) N^2), M the cubic moment."""
    m = F()
    for t, w in enumerate(law):
        for i, q in enumerate(base):
            if t >> i & 1:
                w *= F(8*q**3 - 5*q*q + 4*q - 1, (q-1)**3)
        m += w
    scale = 2**512
    x = -(-m.numerator*scale // m.denominator)
    for p, (a, b) in rows.items():
        cube = (b-a)*(p-1)**3
        x = -(-x*(cube + b*(7*p*p - 2*p + 1)) // cube)
    d = F(c['delta_tail_num'], c['delta_tail_den'])
    k = 1/(1-d)
    require(len(rows) + len(base) == c['pi_P1'], "moment primes")
    return 4*k*F(x, scale)/(27*d*d*225*(30 - F(7001, 1000)*k)*c['pi_P1']**2)


def tail_credit(c, rows, law, old_tail):
    """Section 3 rescales the printed L_tail_hi, so it must dominate the cubic majorant."""
    cubic = majorant(c, rows, law, c['P0'])
    require(cubic <= old_tail, "printed majorant below cubic bound")
    return cubic


def parent(file):
    raw = file.read_bytes()
    require(sha256(raw).hexdigest() == MPFR, "wrong parent MPFR endpoints")
    t = {key: F(int(number), 2**256) for key, number in
         re.findall(r'  (\w+) + = .*?dyadic_256 = (\d+) / 2\^256', raw.decode())}
    u = (t['I0_hi'] + t['L_fin_hi'] + t['L_mid_hi'] + t['L_tail_hi']
         - t['G_p_lo'] - t['Lambda_lo'] - t['R_thm3_lo'])
    require(u <= t['U_tot_hi'] < F('0.999885171263'), "parent sum")
    return u, t['L_tail_hi']


def finish(u, old_tail, factor, gain, charge):
    """Enforce each rounded value in PROOF.md, Section 6, then the exact total."""
    stated = (F('0.999885171263') - F('0.781')*F('0.000173715890')
              - F('0.000088465440') + F('0.000335173962'))
    require(stated == F('0.99999620767491'), "stated sum")
    require(u < F('0.999885171263'), "parent sum")
    require(old_tail > F('0.000173715890'), "printed majorant")
    require(0 < factor < F('0.218637'), "cubic factor")
    require(gain > F('0.000088465440'), "smooth credit")
    require(0 < charge < F('0.000335173962'), "excess charge")
    total = u - old_tail*(1-factor) - gain + charge
    require(total < stated, "insufficient margin")
    return total


def run():
    sm = run_path(str(ROOT / 'smooth.py'))
    stage = run_path(str(ROOT / 'perturb.py'))
    c = sm['parameters'](PARENT, 13100)
    tail(c)
    u, old_tail = parent(ROOT / 'mpfr.txt')
    rows = stage['schedule'](c)
    law = sm['prices'](13100, c['P0'])[2]
    cubic = tail_credit(c, rows, law, old_tail)
    print('L_tail_hi minus cubic majorant floor_2^256', (old_tail-cubic)*2**256//1)
    factor = run_path(str(ROOT / 'tilt.py'))['factor'](rows)
    gain = sm['compute'](13100, PARENT)
    charge = stage['charges'](c, rows)
    for n, v in sorted(charge.items()):
        print(n, 'ceil_1e15', -(-v*10**15//1))
    cost = sum(charge.values())
    print('cost ceil_1e15', -(-cost*10**15//1), 'tilt ceil_1e9', -(-factor*10**9//1))
    total = finish(u, old_tail, factor, gain, cost)
    print('MPFR extension ceil_1e15', -(-total*10**15//1), 'C90 <= 13081')


if __name__ == '__main__':
    run()
