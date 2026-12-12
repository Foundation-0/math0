"""Checked buffer preparation for the C kernels. No floating-point conversions."""

from ctypes import CDLL, POINTER, c_int, c_int64, memset, sizeof
from pathlib import Path
import subprocess


LIBRARY = Path(__file__).resolve().parents[1] / "build" / "libcerts.so"
ISAS = ("scalar", "AVX2", "AVX-512F")
I64_MAX = (1 << 63) - 1
PTR = POINTER(c_int64)


def ensure_build():
    """Allow the standalone test and benchmark scripts to run from a clean tree."""
    if not LIBRARY.is_file() or not LIBRARY.with_name("libscalar.so").is_file():
        subprocess.run(["make", "-s", "all"], cwd=LIBRARY.parents[1], check=True)


def library(path=LIBRARY):
    lib = CDLL(str(path))
    lib.cd_available.argtypes = [c_int]
    lib.cd_verify.argtypes = [c_int] * 7 + [PTR, PTR]
    lib.cd_verify_repeat.argtypes = [*lib.cd_verify.argtypes, c_int]
    lib.cd_paley.argtypes = [c_int, c_int, c_int, PTR, PTR]
    for function in (lib.cd_available, lib.cd_verify, lib.cd_verify_repeat, lib.cd_paley):
        function.restype = c_int
    return lib


def available(lib):
    return [isa for isa in range(len(ISAS)) if lib.cd_available(isa)]


def _array(rows, n):
    data = (c_int64 * (n * len(rows)))()
    for i, row in enumerate(rows):
        if len(row) != n:
            raise ValueError("ragged input")
        for j, x in enumerate(row):
            if type(x) is not int or not -I64_MAX - 1 <= x <= I64_MAX:
                raise ValueError("expected int64 input")
            data[i * n + j] = x
    return data


def matrix_args(record):
    """Return input matrix, ABI arguments (excluding ISA), and output buffer."""
    kind = record["kind"]
    if kind in ("design", "srg"):
        if any(type(x) is not int or not 0 <= x <= 128 for x in record["parameters"]):
            raise ValueError("invalid native parameter")
    if kind == "design":
        v, b, r, k, lam = record["parameters"]
        blocks = record["blocks"]
        if b != len(blocks):
            raise ValueError("invalid block count")
        for block in blocks:
            if len(block) != k or any(type(x) is not int or not 0 <= x < v for x in block):
                raise ValueError("invalid block dimensions or labels")
            if len(set(block)) != k:
                raise ValueError("duplicate point")
        rows = [[int(i in block) for block in blocks] for i in range(v)]
        code, params = 3, (r, lam, k)
    else:
        rows = record["matrix"]
        if kind == "srg":
            v, k, lam, mu = record["parameters"]
            if v != len(rows):
                raise ValueError("invalid vertex count")
            code, params = 4, (k, lam, mu)
        elif kind in ("hadamard", "conference"):
            code = 0 if kind == "hadamard" else {"symmetric": 1, "skew": 2}[record["construction"]]
            params = (0, 0, 0)
        else:
            raise ValueError("no native representation")
    m, n = len(rows), len(rows[0]) if rows else 0
    if not 1 <= m <= 128 or not 1 <= n <= 128 or (code != 3 and m != n):
        raise ValueError("invalid native dimensions")
    output = (c_int64 * (m * m))()
    return rows, (code, m, n, *params, _array(rows, n), output)


def transform_args(vectors):
    count = len(vectors)
    if not 1 <= count <= 1 << 20:
        raise ValueError("invalid vector count")
    n = len(vectors[0])
    if n not in (12, 20, 24):
        raise ValueError("invalid transform order")
    return n, count, _array(vectors, n), (c_int64 * (n * count))()


def products(matrix, vectors):
    """Reference products, flattened in vector-major order."""
    return [sum(a * b for a, b in zip(row, x, strict=True)) for x in vectors for row in matrix]


def reference(code, rows):
    if code == 4:
        return [sum(a * b for a, b in zip(row, col))
                for row in rows for col in zip(*rows)]
    vectors = list(zip(*rows)) if code < 3 else rows
    return products(vectors, vectors)


def probes(n):
    """All columns, both safe limits, cancellation and non-periodic inputs."""
    limit = I64_MAX // n
    yield [0] * n
    for i in range(n):
        yield [int(j == i) for j in range(n)]
    for x in (limit, -limit, 1, -1):
        yield [x] * n
        yield [x * (-1) ** j for j in range(n)]
    for i in range(64):
        yield [((i + 53) ** 3 * (j + 7) ** 5 % 2000003) - 1000001 for j in range(n)]


def cross_check(records, lib):
    """Compare each returned int64 byte for byte with the Python oracle."""
    isas = available(lib)
    if 0 not in isas:
        raise RuntimeError("scalar kernel unavailable")
    matrices = vectors = cells = 0
    for record in records:
        if record["kind"] not in ("hadamard", "conference", "design", "srg"):
            continue
        rows, args = matrix_args(record)
        expected = reference(args[0], rows)
        for isa in isas:
            memset(args[-1], 0xA5, sizeof(args[-1]))
            if lib.cd_verify(isa, *args) != 1 or list(args[-1]) != expected:
                raise ValueError(f"{record['name']} {ISAS[isa]} matrix mismatch")
        matrices += 1
        cells += len(expected)
        if record.get("construction") != "Paley I" or len(rows) not in (12, 20, 24):
            continue
        inputs = list(probes(len(rows)))
        batch = transform_args(inputs)
        expected = products(rows, inputs)
        for isa in isas:
            memset(batch[-1], 0xA5, sizeof(batch[-1]))
            if lib.cd_paley(isa, *batch) != 1 or list(batch[-1]) != expected:
                raise ValueError(f"{record['name']} {ISAS[isa]} transform mismatch")
        vectors += len(inputs)
        cells += len(expected)
    return matrices, vectors, cells
