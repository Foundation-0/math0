"""Integer certificate for the explicit constants of PROOF.tex.

All comparisons clear denominators or raise to positive integral powers.
No analytic statement is inferred by testing a finite set of inputs.
"""
from math import factorial
from pathlib import Path
import json
import sys


class Rejection(Exception):
    pass


def bound(truth, what):
    if not truth:
        raise Rejection(what)


def load_spec(file):
    def unique(items):
        out = {}
        for name, number in items:
            bound(name not in out, name)
            out[name] = number
        return out

    def wrong_type(value):
        raise Rejection(value)

    return json.loads(file.read_bytes(), object_pairs_hook=unique,
                      parse_float=wrong_type, parse_constant=wrong_type)


def taylor_check(b):
    """Independent majorant for quadratic localization, beyond term counting.

    Use absolute coefficient sums of jets in two formal variables h,k,
    weighted by R^(-degree), R=256. Retain h^i k^j through i,j <= 2.
    h denotes a shift in one left frequency direction, k in one of the
    two sheared right directions of section 4. A coefficient can itself
    be a sum of products of left/right/output factors, bounded by summing
    their product norms. Track powers of d outside the norm, charging 2
    for each inverse d and 5 for a positive d. All products submultiply.
    """
    R = 256
    # Left delta u = h(1 or -u)/(N(X + 0 or h/N)).
    # Right delta v = k(1 or -W)/(N(Y + 0 or k/M)).
    # Thus N times each jet is bounded by 16/R. Delta W = T delta v.
    bound(3 * 4 * R <= 16 * (R - 4), "angular jets")
    # Delta d <= 32/(NR). Inverse d jet norm <= 4, change <= 256/(NR).
    bound(2 * R <= 4 * (R - 64) and 2 * 4 * 32 <= 256, "reciprocal jets")
    # Change of N(X+Y/T)/d: numerator <=8N, increment <=2/R.
    # Exponential also includes the output shift at most (1+1+4)/R.
    bound(8 * (8 * 256 + 2 * 4 + 6) < 73 * R, "phase jets")
    # The constant phase is left intact. Higher powers vanish above degree 4.
    exp_cap = sum(73**i * (24 // factorial(i)) for i in range(5))
    bound(exp_cap < 24 * 2**26, "exponential Taylor polynomial")
    # Taylor on each single-variable cutoff only needs two derivatives.
    bound(2*R**2 + 32*R + 16**2 <= 4*R**2, "cutoff jet")
    window = 2 ** (b['smooth_bits'] + 1)
    # One d before the derivatives costs <=6. Multiplication by
    # i! j! R^(i+j) recovers an unweighted differentiated coefficient.
    s = 9 * 6 * 2**26 * window**5 * 4 * R**4
    bound(s < 2**b['local_symbol_bits'], "bilinear jet total")
    a = 3 * 2**26 * window**2 * 2 * R**2
    bound(a*a*b['tile_sum'] < 4**b['linear_bits'], "linear jet total")


def audit(b):
    bound(type(b) is dict, 'object')
    used = set()

    def read(name):
        used.add(name)
        val = b.get(name)
        bound(type(val) is int and 0 <= val <= 2048, name)
        return val

    def bits(stem):
        return read(stem + '_bits')

    used.add('neighbors')
    # The ordered child differences covering x<x' under adjacent parents.
    differences = sorted({z-x for x in (0, 1) for z in (2, 3) if z-x > 1})
    bound(b.get('neighbors') == differences and all(type(x) is int for x in b['neighbors']),
          'parents')
    bound(read('determinant') == 2, "unsigned area normalization")
    # Endpoint 27 r^4 = 16, lattice perturbation with diameter at least one.
    bound(0 < 27 * read('disk_radius_fourth_num') == 16 * read('disk_radius_fourth_den'),
          'disk')
    r = read('lattice_radius_den')
    bound(2 < r*r and 9*(2*r+2) <= 8*r*r and 2 < r, 'lattice')
    # Separate one-pin note. Angular ordering, Holder exponent and two tails.
    bound(factorial(3) <= 2**3 and 2 * 4 * 3 + 2 == 26, 'pinned L2')
    near, far, step, width_inv, ball_inv = 1, 2, 10, 4, 100
    bound(8*(far**2-near**2) == 3*2*width_inv, 'pinned sector mass')
    bound(far**2 <= width_inv and near**2*(step*width_inv-1) > 2*width_inv
          and far*(1+step) < ball_inv, 'pinned determinant gaps')
    # Clear d in the determinant on a shifted line. This polynomial has
    # degrees at most 2 in d and at most 1 in m and t (third abscissa
    # minus the first). Interpolation on the product grid suffices.
    for d in (1, 2, 4):
        for m in (-1, 1):
            for t in (0, 1):
                numerator = d*(m*d*t+1) - (m*d)*t*d
                bound(numerator == d, 'shifted area')
    # Norm balance from integrating min(2 M^(4/3) |t|^(-1/3), ...)
    # exponents expressed in thirds.
    bound(2*4+3-2 == 3*3 and 2*4 == 8, 'density scaling')

    # Cutoff integral by the beta identity, derivative bounds by the
    # coefficient norm of the expanded polynomial and its derivatives.
    mass = read('cutoff_mass')
    bound(factorial(4)**2 * mass == factorial(9), 'normalization')
    chi = bits('chi')
    bound(mass * 16 * 8**3 < 2**chi, 'cutoff')
    smooth = bits('smooth')
    bound(chi + 4 <= smooth, 'two dilated derivatives')
    kernel = bits('kernel')
    bound(4*8*6*2**chi < 2**48 and 48+2 <= kernel, 'inverse kernel decay')
    shift = bits('shift')
    bound(90 * 2**kernel < 2**shift, 'FTC derivative')
    z = read('empty_factor')
    bound(z >= 4 and (2*5**2+2)**2 <= 2**12, 'zero set and variation')
    low, mixed = bits('low'), bits('mixed')
    bound(4*4**shift*z*z <= 2**low, 'two low cutoffs')
    bound(2*z*z * 4**(1+shift+12+bits('linear')) <= 4**mixed, 'one low cutoff')

    # Windows in units of 1/4. Gap in [1/2, 5] for both branches.
    for i in differences:
        bound(4*i-1-5 >= 2 and 4*i+5+1 <= 20, 'extension')
    p = read('gap_order')
    bound(7 <= p and max(2**p, 5) <= 2**8, 'amplitude')
    bound(6 * 2**8 >= 5**4, 'curvature')
    ks = bits('kernel_osc')
    bound(2 + 2*3 <= 4*3 and ks >= 16 + 2 + 8//2, 'monotone van der Corput')
    hx, vy, op = bits('horizontal'), bits('vertical'), bits('global_L2')
    bound(2**17 + 2**ks <= 4**hx, 'squared autocorrelation')
    bound(4*4**2 == 2**6 and hx + 1 + 1 <= vy, 'D and square root factors')
    bound(8 - 4 >= 4 and 2**3 == 8, 'frequency separation at 32')
    bound(max(2**2 * 8, 2*3*2*32) * 4**vy <= 4**op, 'weighted convolution')

    # Direct product-rule envelope in addition to the Taylor check.
    bound(read('moment_degree') == 2, 'moments')
    bound(read('cutoffs') == 5, 'windows')
    choices, size, atom = read('term_choices'), read('coefficient'), read('atom_bound')
    bound(choices >= (9+5+3)*8 and size >= 9 and atom >= 8, 'product rule')
    bound(1 - 2 * 4 >= -p, 'd powers')
    tile = read('tile_sum')
    bound(2 + 4 <= 8 and 8*8 <= tile, 'tile sum')
    cost = choices * size * atom**3
    loc, hh = bits('local_symbol'), bits('high')
    bound(9 * cost**4 * 2**(5*smooth) <= 2**loc, 'symbol budget')
    bound((3 * cost**2 * 2**(2*smooth+8))**2 * tile <= 4**bits('linear'), 'linear budget')
    bound(5 * tile**2 * 4**(loc+op+1) <= 4**hh, 'sector overlap')
    taylor_check(b)

    # Exponents cleared over the common denominators 2w and 6w*split.
    w, split, den = read('weight_den'), read('coarse_den'), read('sum_den')
    bound(w >= 1 and split >= 2 and den >= 1, 'exponent domains')
    bound(den * (w*split - 4*w - split) >= 2*w*split, 'mixed exponent')
    bound(den * (w-3-3*split) > 6*w*split, 'two high exponents')
    for power, multiple, limit in ((w, 2, read('weight_sum')), (den, 1, read('series_factor'))):
        # k / (k - multiple) < 2^(1/power), via integer binomial recurrence.
        bound(limit > multiple, 'positive series')
        base = limit - multiple
        diff = 0
        for i in range(power):
            diff = diff * limit + multiple * base**i
        bound(diff < base**power, 'geometric sum')
    pair = bits('pair')
    series = read('series_factor')
    bound(2**low + (2**(mixed+2) + 2**(hh+3)*series)*series < 2**pair,
          'sum of bands')
    bound(2 * 2 * len(differences) * read('weight_sum') <= 2400 and
          2400 * 2**pair < 2**bits('threshold'), 'global strict margin')
    bound(used == set(b), 'unexpected key')


def main():
    file = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name('bounds.json')
    data = load_spec(file)
    audit(data)
    tests = []
    for name in data:
        if name == 'neighbors':
            tests.extend([dict(data, neighbors=[0, 3]), dict(data, neighbors=[2, 0])])
        else:
            tests.append({**data, name: 0})
    for entry in tests:
        try:
            audit(entry)
        except Rejection:
            continue
        raise Rejection('missed negative control')
    bound(len(tests) == 35, 'mutation coverage')
    print('PASS integer inequalities and Taylor majorants, 35/35 controls rejected')


if __name__ == '__main__':
    try:
        main()
    except (Rejection, OSError, ValueError) as exc:
        sys.exit(f'FAIL {exc}')
