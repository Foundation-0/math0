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
    require(0 < factor < F(219, 1000), "cubic factor")
    require(gain > F('0.000088465440'), "smooth credit")
    require(0 < charge < F('0.0003355'), "excess charge")
    total = u - old_tail*(1-factor) - gain + charge
    require(total < F('0.999997'), "insufficient margin")
    return total


def run():
    sm = run_path(str(ROOT / 'smooth.py'))
    stage = run_path(str(ROOT / 'perturb.py'))
    c = sm['parameters'](PARENT, 13100)
    tail(c)
    u, old_tail = parent(ROOT / 'mpfr.txt')
    rows = stage['schedule'](c)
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
