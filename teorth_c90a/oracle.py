"""Independent reconstruction using Arb dyadics, exact Shearer mass and exact credit."""
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import json
import runpy

HERE = Path(__file__).parent
SOURCE = HERE / 'cert_90a_ub.json'


def endpoint(path):
    data = path.read_bytes()
    if sha256(data).hexdigest() != '51612a932a56242fee78623806a587b605c61ad6c3cbc624c6449a9f58562433':
        raise ValueError("Arb log has changed")
    terms = []
    for line in data.decode().splitlines():
        if '(dyadic_256' in line:
            terms.append(Fraction(int(line.split('=')[-1].split('/')[0]), 1 << 256))
    finite, middle, cubic, divisors, cross, difference = terms
    return finite + middle - divisors - cross - difference, cubic


def cubic_majorant():
    """Upper bound for the parent cubic majorant 4cM/(27 d^2 225 (30-7.001c) N^2)."""
    tilt = runpy.run_path(str(HERE / 'tilt_oracle.py'))
    raw = SOURCE.read_bytes()
    if sha256(raw).hexdigest() != tilt['PIN']:
        raise ValueError("certificate hash")
    data = json.loads(raw)
    weighted, _ = runpy.run_path(str(HERE / 'smooth_oracle.py'))['shearer'](data['P0'], 13100)
    # weighted[s] = W(s) * prod(1 - 1/q); conditioning on q in s costs sum_{t>=1} (t+1)^3 q^-t.
    moment = Fraction(0)
    for s, w in enumerate(weighted):
        for i, q in enumerate(data['P0']):
            if s >> i & 1:
                x = Fraction(1, q)
                w *= (1 + 4*x + x*x) / (1 - x)**4 - 1
        moment += w
    unit = 1 << 600
    acc = -(-moment.numerator * unit // moment.denominator)
    count = len(data['P0'])
    for p, d, b in tilt['parameters'](data, 31):
        # E D^3 = 1 + c (7p^2 - 2p + 1) / (p - 1)^3 with c = b / (b - d).
        low = (b - d) * (p - 1) ** 3
        acc = -(-acc * (low + b * (7 * p * p - 2 * p + 1)) // low)
        count += 1
    if count != data['pi_P1'] or count != 664579:
        raise ValueError("cubic moment primes")
    delta = Fraction(data['delta_tail_num'], data['delta_tail_den'])
    c = 1 / (1 - delta)
    return Fraction(4 * acc, unit) * c / (
        27 * delta**2 * 225 * (30 - Fraction(7001, 1000) * c) * count**2)


def replay(name, *args):
    program = runpy.run_path(str(HERE / (name + '_oracle.py')))
    return program['evaluate'](SOURCE, *args)


def verify():
    subtotal, cubic = endpoint(HERE / 'arb.txt')
    bound = cubic_majorant()
    if bound > cubic:
        raise ValueError("printed majorant below cubic bound")
    print("floor((L_tail_hi - cubic majorant) * 2^256)", (cubic - bound) * 2**256 // 1)
    extra, q = replay('smooth', 13100)
    factor = replay('tilt')
    charge = replay('perturb')
    # Each stated decimal in PROOF.md, Sections 3 and 6.
    if factor >= Fraction('0.216766') or extra <= Fraction('0.000088465440'):
        raise ValueError("weak reduction")
    if cubic <= Fraction('0.000173715890') or not 0 < charge < Fraction('0.000335173962'):
        raise ValueError("stated bounds")
    if not 0 < subtotal+cubic < q or 1 - q + subtotal + cubic >= Fraction('0.999885171263'):
        raise ValueError("parent inequality")
    remaining = q - subtotal - cubic*factor + extra - charge
    if remaining <= Fraction('0.00000418054'):
        raise ValueError("insufficient margin")
    print("Arb extension floor(margin * 10^18)", remaining*10**18//1, "C90 <= 13081")


if __name__ == '__main__':
    verify()
