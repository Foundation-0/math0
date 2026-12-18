"""Independent reconstruction using Arb dyadics, exact Shearer mass and exact credit."""
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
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


def replay(name, *args):
    program = runpy.run_path(str(HERE / (name + '_oracle.py')))
    return program['evaluate'](SOURCE, *args)


def verify():
    subtotal, cubic = endpoint(HERE / 'arb.txt')
    extra, q = replay('smooth', 13100)
    factor = replay('tilt')
    charge = replay('perturb')
    if factor >= Fraction(217, 1000) or extra <= Fraction(88465, 10**9):
        raise ValueError("weak reduction")
    if not 0 < subtotal+cubic < q:
        raise ValueError("parent inequality")
    remaining = q - subtotal - cubic*factor + extra - charge
    if remaining <= Fraction(418, 10**8):
        raise ValueError("insufficient margin")
    print("Arb extension floor(margin * 10^18)", remaining*10**18//1, "C90 <= 13081")


if __name__ == '__main__':
    verify()
