"""Independent check via Sylvester matrices and Lagrange interpolation."""

from math import isqrt, prod

FIELD = 65537


def nonsingular(matrix):
    n = len(matrix)
    for i in range(n):
        pivot = next((j for j in range(i, n) if matrix[j][i] % FIELD), None)
        if pivot is None:
            raise AssertionError("singular Sylvester matrix")
        matrix[i], matrix[pivot] = matrix[pivot], matrix[i]
        inverse = pow(matrix[i][i], FIELD-2, FIELD)
        for j in range(i+1, n):
            factor = matrix[j][i] * inverse % FIELD
            if factor:
                for k in range(i+1, n):
                    matrix[j][k] = (matrix[j][k] - factor * matrix[i][k]) % FIELD


def sylvester(a, b):
    return [
        [0]*k + coeffs + [0]*(width-k-1)
        for coeffs, width in [(a, len(b)-1), (b, len(a)-1)]
        for k in range(width)
    ]


def det(rows):
    if len(rows) == 1:
        return rows[0][0]
    return sum((-1)**j * v * det([r[:j]+r[j+1:] for r in rows[1:]])
               for j, v in enumerate(rows[0]) if v)


def coefficients(fun, degree):
    a, b = fun(0), fun(1)
    if degree == 1:
        return [b-a, a]
    high = (b+fun(-1)-2*a)//2
    return [high, b-a-high, a]


def point(t):
    # At the specialization the two slopes are 70 and 54.
    def h(x, j):
        return x*x + (70-16*j)*x - 135

    def edge(r, j):
        return (t-r)**2 + 16*j*t*r

    def label(r, k):
        return h(t if k < 2 else r, k % 2)

    def evaluate(f, g, df=2, dg=2):
        return det(sylvester(coefficients(f, df), coefficients(g, dg)))

    a = v = w = 1
    for k in range(4):
        i, j = divmod(k, 2)
        df = 1 if i == j else 2

        def equal(r):
            if i == j:
                return t+r+70-16*i
            return h(t, i)-h(r, j)

        for z in (0, 1):
            a *= evaluate(lambda r: h(t, i)-edge(r, z), lambda r: h(r, j)-edge(r, 1-z))
            for x in range(4):
                if x != j+2:
                    a *= evaluate(equal, lambda r: label(r, x)-edge(r, z), df)
        for x in range(5):
            def value(r):
                return edge(r, 0) if x == 4 else label(r, x)
            v *= evaluate(equal, lambda r: value(r)-16*t*t, df)
            w *= evaluate(equal, lambda r: value(r)-16*r*r, df)
        v *= evaluate(equal, lambda r: r+15*t, df, 1)
        w *= evaluate(equal, lambda r: t+15*r, df, 1)
    a *= (t-1)*(t+1)*(h(t, 0)-(t+1)**2)*(h(t, 1)-(t-1)**2)
    return a % FIELD, v % FIELD, w % FIELD


def recover(samples):
    out = [0]*len(samples)
    for i, value in enumerate(samples):
        others = [j for j in range(len(samples)) if i != j]
        row = [value * pow(prod(i-j for j in others), FIELD-2, FIELD) % FIELD]
        for j in others:
            row = [(a-j*b) % FIELD for a, b in zip([0]+row, row+[0])]
        out = [(a+b) % FIELD for a, b in zip(out, row)]
    return out


def oracle():
    if any(FIELD % k == 0 for k in range(2, isqrt(FIELD)+1)):
        raise AssertionError("composite modulus")
    a, b, c = zip(*(point(x) for x in range(109)))
    u = recover(a)
    v, w = recover(b[:67]), recover(c[:67])
    if not u[-1]*v[-1]*w[-1] or any(v[:6]+w[:6]):
        raise AssertionError("incorrect degree or valuation")
    nonsingular(sylvester(u, [i*x for i, x in enumerate(u)][1:]))
    nonsingular(sylvester(v[6:], w[6:]))
    return [u, v, w]


if __name__ == "__main__":
    print(oracle())
