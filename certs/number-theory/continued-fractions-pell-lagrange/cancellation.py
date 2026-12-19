"""A binary64 experiment, separate from the integer certificate verifier."""

from sys import float_info


def rounded(n):
    """Round a non-negative integer in this experiment to 53 bits, ties to even."""
    step = 1 << max(0, n.bit_length() - 53)
    q, r = divmod(n, step)
    if 2 * r > step or (2 * r == step and q % 2):
        q += 1
    return q * step


def check(x, y, expected_products, expected_inputs):
    # The columns use x-1, x, x+1 in that order.
    xs = (x - 1, x, x + 1)
    exact = tuple(z * z - 61 * y * y for z in xs)
    if exact != (2 - 2 * x, 1, 2 + 2 * x):
        raise ValueError("invalid Pell witness")

    # Round each exact product once, then subtract.
    products = tuple(float(z * z) - float(61 * y * y) for z in xs)
    model = tuple(rounded(z * z) - rounded(61 * y * y) for z in xs)
    if products != model or products != expected_products:
        raise ValueError("unexpected rounding of exact products")

    # Conversion before multiplication can change the result as well.
    v = float(y)
    inputs = tuple(u * u - 61.0 * v * v for u in map(float, xs))
    b = rounded(y)
    rhs = rounded(rounded(61 * b) * b)
    model = tuple(rounded(rounded(z) ** 2) - rhs for z in xs)
    if inputs != model or inputs != expected_inputs or any(r == 1.0 for r in inputs):
        raise ValueError("unexpected binary64 norm")
    print(f"D=61 x={x} y={y}  exact={exact}  products={products}  inputs={inputs}")


def main():
    if (float_info.radix, float_info.mant_dig, float_info.max_exp) != (2, 53, 1024):
        raise RuntimeError("binary64 required")
    x, y = 1766319049, 226153980
    if x * x <= 2**53 or rounded(x * x) != rounded(61 * y * y):
        raise ValueError("missing cancellation")
    first = (-3532638208, 0, 3532638208)
    check(x, y, first, first)

    # Squaring the unit gives three distinct integers with a single encoding.
    X, Y = x * x + 61 * y * y, 2 * x * y
    if not (float(X - 1) == float(X) == float(X + 1) == rounded(X)):
        raise ValueError("missing input collision")
    check(X, Y, (0,) * 3, (2**72,) * 3)


if __name__ == "__main__":
    main()
