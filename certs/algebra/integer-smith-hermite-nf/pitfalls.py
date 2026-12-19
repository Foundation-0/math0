"""Binary64 determinant and numerical rank failures on exact integer inputs."""

from math import gcd, hypot
from sys import float_info


# Each tuple gives n, the exact determinant k, and the rounded ad - bc.
_CASES = {
    "unit-to-zero": (2**26 + 1, 1, 0),
    "unit-to-two": (2**26 + 2, 1, 2),
    "torsion-to-zero": (2**27, 2, 0),
}


def examples():
    """Consecutive entries in the first row force the first Smith factor to 1."""
    return {
        name: [[n, n - 1], [2 * n + k, 2 * n + k - 2]]
        for name, (n, k, _) in _CASES.items()
    }


def check():
    """Test separately rounded products and a relative SVD rank cutoff."""
    if (float_info.radix, float_info.mant_dig, float_info.max_exp) != (2, 53, 1024):
        raise RuntimeError("these examples require binary64")
    for name, ((a, b), (c, d)) in examples().items():
        _, k, expected = _CASES[name]
        det = a * d - b * c
        if gcd(a, b, c, d) != 1 or det != k:
            raise ValueError(f"{name} has the wrong Smith factors")
        if any(float(x) != x for x in (a, b, c, d)):
            raise ValueError(f"{name} rounds an input")
        rounded = float(a) * float(d) - float(b) * float(c)
        if rounded != expected:
            raise ValueError(f"{name} gave determinant {rounded}")

        # The squared hypotenuses are ||A||_F^2 +/- 2 det(A), hence their
        # square roots sum to twice the largest singular value. Give the
        # smaller one the benefit of the exact determinant to avoid cancellation.
        largest = (hypot(a + d, b - c) + hypot(a - d, b + c)) / 2
        smallest = abs(det) / largest
        cutoff = 2 * float_info.epsilon * largest
        # Independent integer proof of the cutoff using sigma_max >= |c|.
        if abs(det) * 2**51 >= c * c or not 0 < smallest < cutoff < largest:
            raise ValueError(f"{name} failed to exhibit rank loss")
        print(f"{name} det={det} binary64={rounded:g} Smith=(1,{k}) "
              f"rank=2 numerical_rank=1 sigma_min={smallest:.4g} cutoff={cutoff:.4g}")


if __name__ == "__main__":
    check()
