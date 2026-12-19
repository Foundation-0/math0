"""Integer certificates for binary64 conversion, multiplication and summation.

All operands are integral and all magnitudes are below 2**80. The only
relevant rounding is to a 53-bit significand, with ties going to even.
"""

CASES = ((20, 1), (20, 3), (22, 1))


def _round(x):
    quantum = 1 << max(0, abs(x).bit_length() - 53)
    quotient, remainder = divmod(x, quantum)
    if 2 * remainder > quantum or (2 * remainder == quantum and quotient % 2):
        quotient += 1
    return quotient * quantum


def generate(tables):
    cases = []
    for n, k in CASES:
        steps = []
        total = 0
        for j in range(k, n + 1):
            a, b = tables["s"][n][j], tables["S"][j][k]
            x, y = _round(a), _round(b)
            product = _round(x * y)
            total = _round(total + product)
            steps.append([j, a * b, x, y, product, total])
        cases.append(dict(n=n, k=k, largest=max(abs(row[1]) for row in steps),
                          residual=total, steps=steps))
    return cases


def _nearest(x, y):
    """Check the proposed result against the midpoints to its neighbours."""
    if abs(x) >= 1 << 80:
        raise ValueError("outside the integral witness range")
    if abs(x) <= 1 << 53:
        return x == y
    if x < 0:
        x, y = -x, -y
    if y < 1 << 53:
        return False
    above = 1 << (y.bit_length() - 53)
    if y % above:
        return False
    # At a power of two the predecessor lies in the preceding binade.
    below = above // 2 if y & (y - 1) == 0 else above
    error = 2 * (x - y)
    return (-below < error < above or
            (error in (-below, above) and (y // above) % 2 == 0))


def verify(cases, tables):
    if type(cases) is not list or len(cases) != len(CASES):
        raise ValueError("missing cancellation case")
    count = 0
    for case, (n, k) in zip(cases, CASES):
        fields = {"n", "k", "largest", "residual", "steps"}
        if type(case) is not dict or case.keys() != fields:
            raise ValueError("wrong cancellation record")
        if any(type(case[f]) is not int for f in fields - {"steps"}):
            raise ValueError("non-integral witness")
        steps = case["steps"]
        if (case["n"], case["k"]) != (n, k) or type(steps) is not list or len(steps) != n - k + 1:
            raise ValueError("wrong cancellation bounds")
        exact = total = peak = 0
        for j, row in enumerate(steps, k):
            if type(row) is not list or len(row) != 6 or any(type(i) is not int for i in row):
                raise ValueError("malformed cancellation step")
            index, term, x, y, product, result = row
            a, b = tables["s"][n][j], tables["S"][j][k]
            if index != j or term != a * b:
                raise ValueError("wrong exact term")
            if not (_nearest(a, x) and _nearest(b, y) and _nearest(x * y, product)
                    and _nearest(total + product, result)):
                raise ValueError(f"bad rounding at ({n}, {k}, {j})")
            total = result
            exact += term
            peak = max(peak, abs(term))
            count += 1
        if exact or not total or case["residual"] != total or case["largest"] != peak:
            raise ValueError("wrong cancellation result")
        if peak <= 2**53 or ((n, k) != (20, 1) and (peak <= 10**19 or abs(total) <= 1000)):
            raise ValueError("witness below its stated bounds")
    return dict(cancellation_cases=len(cases), rounded_steps=count)
