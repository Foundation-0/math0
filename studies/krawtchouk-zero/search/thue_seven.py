"""Check the offset-seven identities and witnesses, and replay with PARI/GP when available."""

import argparse
import ast
from itertools import product
from math import comb, gcd, isqrt, prod
import re
import shutil
import subprocess
import sys


CUBIC_COEFFICIENTS = (1, -21, 35, -7)
THUE_BOUND = 23296
WITNESSES = [(2, 47, 21), (3, 14, 5)]


def cubic(y, x):
    a, b, c, d = CUBIC_COEFFICIENTS
    return a*y**3 + b*y**2*x + c*y*x**2 + d*x**3


def check_witness(a, b, k):
    if not (0 <= a <= k and a + b == 2*k + 7):
        raise RuntimeError(f"Offset or order mismatch at {(a, b, k)}")
    coeff = sum((-1)**j * comb(a, j) * comb(b, k-j)
                for j in range(max(0, k-b), min(a, k) + 1))
    if coeff != 0:
        raise RuntimeError(f"Direct coefficient mismatch at {(a, b, k)}")


def check_identities_and_witnesses():
    # Each side has degree at most three in each variable, so a 4-by-4
    # grid of exact values determines the two polynomial identities.
    for a, b in product(range(4), repeat=2):
        offset = sum(
            (-1)**j * comb(7, 2*j)
            * prod(2*(a-i) for i in range(j))
            * prod(2*(b-i) for i in range(3-j))
            for j in range(4)
        )
        x, y = 4*a + 1, 4*b + 3
        form = cubic(y, x)
        t, s = 3*y - 7*x, 2*x - y
        if 8*offset != form + 32*t:
            raise RuntimeError(f"Centered offset identity mismatch at {(a, b)}")
        if form != t*(13*t*t + 154*t*s + 588*s*s) + 728*s**3:
            raise RuntimeError(f"Cubic factorization in t and s failed at {(x, y)}")

    if THUE_BOUND != 32*abs(cubic(7, 3)) or THUE_BOUND != 2**8 * 7 * 13:
        raise RuntimeError("Thue divisor bound factorization mismatch")
    for a, b, k in WITNESSES:
        check_witness(a, b, k)
        u, v = (b, a) if a % 2 else (a, b)
        x, y = 2*u + 1, 2*v + 1
        g = gcd(x, y)
        x, y = x//g, y//g
        h = cubic(y, x)
        if h == 0 or THUE_BOUND % h or g*g*h != -32*(3*y - 7*x):
            raise RuntimeError(f"Thue witness mismatch at {(a, b, k)}")
    print(f"WITNESS_OK offset-seven identities and ordered zeros {WITNESSES}")


def ordered_zeros(gp):
    divisors = [d for d in range(1, THUE_BOUND + 1) if THUE_BOUND % d == 0]
    command = (
        f"T=thueinit(Pol({list(CUBIC_COEFFICIENTS)}),1);\n"
        f"for(d=1,#{divisors},print(thue(T,{divisors}[d])));\n"
    )
    result = subprocess.run([gp, "-q", "-f"], input=command, capture_output=True,
                            text=True, check=True)
    lines = result.stdout.splitlines()
    if result.stderr or len(lines) != len(divisors):
        raise RuntimeError(f"PARI/GP enumeration failed: {result.stderr}")

    zeros = set()
    for d, line in zip(divisors, lines):
        for y, x in ast.literal_eval(line):
            if cubic(y, x) != d:
                raise RuntimeError(f"Thue value mismatch at {(y, x, d)}")
            numerator = 32*(7*x - 3*y)
            if gcd(x, y) != 1 or numerator <= 0 or numerator % d:
                continue
            g = isqrt(numerator // d)
            if g*g*d != numerator or not (g*x % 2 and g*y % 2):
                continue
            for sign in (-1, 1):
                # Simultaneously negating x and y supplies the negative divisor.
                u, v = (sign*g*x - 1)//2, (sign*g*y - 1)//2
                if u % 2 or v % 2 != 1:
                    continue
                for a, b in ((u, v), (v, u)):
                    if a < 0 or b - a < 7:
                        continue
                    k = (a + b - 7)//2
                    check_witness(a, b, k)
                    zeros.add((a, b, k))
    return sorted(zeros)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--gp", help="path to the PARI/GP executable")
    parser.add_argument("--require-gp", action="store_true",
                        help="fail if PARI/GP cannot be run")
    args = parser.parse_args()

    check_identities_and_witnesses()
    gp = shutil.which(args.gp or "gp")
    if gp is None:
        required = args.require_gp or args.gp is not None
        print("PARI_GP_UNAVAILABLE full Thue enumeration completeness was not "
              "replayed locally and requires external PARI/GP.",
              file=sys.stderr if required else sys.stdout)
        return 1 if required else 0

    try:
        version = subprocess.run([gp, "--version"], capture_output=True,
                                 text=True, check=True)
        match = re.search(r"\bVersion (\d+\.\d+\.\d+)\b", version.stdout + version.stderr)
        if match is None:
            raise RuntimeError("Unable to identify the PARI/GP version")
        zeros = ordered_zeros(gp)
        if zeros != WITNESSES:
            raise RuntimeError(f"Unexpected ordered zeros: {zeros}")
    except (OSError, RuntimeError, subprocess.SubprocessError, SyntaxError, ValueError) as error:
        print(f"PARI_GP_FAILED {error}", file=sys.stderr)
        return 1
    print(f"THUE_OK PARI/GP {match[1]} ordered zeros {zeros}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
