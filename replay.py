"""Optional hardware cross-check. The integer proofs never import this module."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import certificates


def main():
    info = sys.float_info
    if (info.radix, info.mant_dig, info.max_exp, info.rounds) != (2, 53, 1024, 1):
        raise RuntimeError("binary64 round-to-nearest arithmetic required")
    tables, _, traces = certificates.read()
    for case in traces:
        n, k = case["n"], case["k"]
        accumulator = float(0)
        rounded_products = float(0)
        for j, exact, x, y, product, result in case["steps"]:
            rounded_products += float(exact)
            a = float(tables["s"][n][j])
            b = float(tables["S"][j][k])
            term = a * b
            accumulator += term
            if (a, b, term, accumulator) != (x, y, product, result):
                raise ValueError(f"binary64 replay differs at ({n}, {k}, {j})")
        if (n, k) == (20, 3) and rounded_products != 684:
            raise ValueError("unexpected residual when converting exact products")
    print("Binary64 replay agrees at every step")


if __name__ == "__main__":
    main()
