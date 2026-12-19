"""Independent integral matrix identity checks with a C11 limb accumulator."""

import ctypes as ct
from functools import lru_cache
from pathlib import Path


@lru_cache(maxsize=1)
def _checker():
    lib = ct.CDLL(str(Path(__file__).resolve().parents[1] / "build" / "libreduce.so"))
    lib.z_product.argtypes = [ct.c_size_t] * 4 + [ct.POINTER(ct.c_uint32), ct.c_size_t]
    lib.z_product.restype = ct.c_int
    return lib.z_product


def _shape(matrix, height, width):
    if (type(matrix) is not list or len(matrix) != height or
            any(type(row) is not list or len(row) != width or
                any(type(x) is not int for x in row) for row in matrix)):
        raise ValueError("invalid integer matrix shape or entries")


def _budget(m, n, p, matrices):
    bits = max((x.bit_length() for mat in matrices for row in mat for x in row), default=0)
    w = max(1, (bits + 31) // 32)
    words = (w + 1) * (m * n + n * p + m * p)
    if w > 512 or words > 1 << 23 or m * n * p * w * w > 1 << 28:
        raise ValueError("integer product exceeds native resource limits")
    return w, words


def verify_product(a, b, c):
    """Check A B = C exactly. Empty rows and zero inner dimensions are valid."""
    matrices = a, b, c
    if any(type(mat) is not list or len(mat) > 512 or
           (mat and type(mat[0]) is not list) for mat in matrices):
        raise ValueError("invalid or oversized integer matrix")
    m, n = len(a), len(b)
    p = len(c[0]) if c else len(b[0]) if b else 0
    if p > 512:
        raise ValueError("too many columns")
    _shape(a, m, n)
    _shape(b, n, p)
    _shape(c, m, p)
    w, words = _budget(m, n, p, matrices)
    packed = (ct.c_uint32 * words)()
    index = 0
    for mat in matrices:
        for row in mat:
            for x in row:
                packed[index] = x < 0
                magnitude = abs(x)
                for k in range(1, w + 1):
                    packed[index + k] = magnitude & 0xffffffff
                    magnitude >>= 32
                index += w + 1
    status = _checker()(m, n, p, w, packed, words)
    if status:
        raise ValueError("integer product mismatch" if status == 1 else "invalid limb data")


def _identity(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def verify(ranks, boundaries, cert):
    """Check d², inverses and U d V on a structurally verified chain record."""
    if (type(ranks) is not list or not ranks or
            any(type(n) is not int or not 0 <= n <= 512 for n in ranks)):
        raise ValueError("invalid native chain ranks")
    if len(ranks) != len(boundaries) + 1 or len(cert["smith"]) != len(boundaries):
        raise ValueError("incorrect boundary count")
    for k, a in enumerate(boundaries):
        m, n = ranks[k:k + 2]
        _shape(a, m, n)
        if k:
            verify_product(boundaries[k - 1], a, [[0] * n for _ in range(ranks[k - 1])])
        form = cert["smith"][k]
        u, v, diag = form["U"], form["V"], form["diag"]
        verify_product(u, form["Uinv"], _identity(m))
        verify_product(v, form["Vinv"], _identity(n))
        # Treat the intermediate as an untrusted witness for two products.
        _budget(m, m, n, (u, a))
        cols = list(zip(*a))
        ua = [[sum(x * y for x, y in zip(row, col)) for col in cols] for row in u]
        verify_product(u, a, ua)
        d = [[0] * n for _ in range(m)]
        if len(diag) > min(m, n):
            raise ValueError("too many diagonal entries")
        for i, x in enumerate(diag):
            d[i][i] = x
        verify_product(ua, v, d)
