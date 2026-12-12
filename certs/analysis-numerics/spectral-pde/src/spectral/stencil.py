"""Exact stencils on flat, row-major integer grids with unit mesh spacing."""

import ctypes as ct
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

OPERATORS = ("laplace5", "laplace9", "helmholtz", "heat", "advdiff")
BOUNDARIES = ("dirichlet", "neumann", "periodic")
PATHS = ("auto", "scalar", "avx2", "avx512f")
_LIBRARY = Path(__file__).resolve().parents[2] / "build" / "libstencil.so"


def _validate(values, rows, cols):
    if any(type(n) is not int or n < 1 for n in (rows, cols)) or len(values) != rows * cols:
        raise ValueError("expected a nonempty rectangular grid")
    if any(type(value) is not int for value in values):
        raise TypeError("grid samples must be integers")


def python_step(values, rows, cols, op, boundary):
    """Return integer numerators and a common denominator using unbounded arithmetic."""
    _validate(values, rows, cols)
    if op not in OPERATORS or boundary not in BOUNDARIES:
        raise ValueError("unknown operator or boundary")
    # Extend rows, then columns, including the four corner ghosts.
    grid = [list(values[i:i + cols]) for i in range(0, len(values), cols)]
    if boundary == "dirichlet":
        grid = [[0] * cols, *grid, [0] * cols]
        grid = [[0, *row, 0] for row in grid]
    elif boundary == "neumann":
        grid = [grid[0], *grid, grid[-1]]
        grid = [[row[0], *row, row[-1]] for row in grid]
    else:
        grid = [grid[-1], *grid, grid[0]]
        grid = [[row[-1], *row, row[0]] for row in grid]

    output = []
    for y in range(1, rows + 1):
        above, line, below = grid[y - 1:y + 2]
        for x in range(1, cols + 1):
            u = line[x]
            dxx = line[x + 1] - 2 * u + line[x - 1]
            dyy = below[x] - 2 * u + above[x]
            lap = dxx + dyy
            if op == "laplace5":
                value, scale = lap, 1
            elif op == "laplace9":
                # Apply a second difference in y to the x second differences.
                top = above[x + 1] - 2 * above[x] + above[x - 1]
                bottom = below[x + 1] - 2 * below[x] + below[x - 1]
                value, scale = 6 * lap + top - 2 * dxx + bottom, 6
            elif op == "helmholtz":
                value, scale = 3 * u - 2 * lap, 2
            elif op == "heat":
                value, scale = 8 * u + lap, 8
            else:
                # Centered transport with Courant numbers (1/8, -1/8).
                dx = line[x + 1] - line[x - 1]
                dy = below[x] - above[x]
                value, scale = 16 * u + 2 * lap - dx + dy, 16
            output.append(value)
    return output, scale


@lru_cache(maxsize=1)
def _library():
    lib = ct.CDLL(str(_LIBRARY))
    lib.stencil_supported.argtypes = [ct.c_int]
    lib.stencil_supported.restype = ct.c_int
    lib.stencil_apply.argtypes = [
        ct.c_size_t, ct.c_size_t, ct.c_int, ct.c_int, ct.c_int,
        ct.POINTER(ct.c_int32), ct.POINTER(ct.c_int64),
    ]
    lib.stencil_apply.restype = ct.c_int
    return lib


def native_paths():
    """List explicit paths compiled and usable on the current host."""
    return tuple(name for i, name in enumerate(PATHS) if i and _library().stencil_supported(i))


class NativeStep:
    """Own both C buffers for repeated evaluation of one fixed input."""

    def __init__(self, values, rows, cols, op, boundary, path="auto"):
        values = tuple(values)
        _validate(values, rows, cols)
        if any(value < -(1 << 31) or value >= 1 << 31 for value in values):
            raise OverflowError("input numerator exceeds signed 32 bits")
        self._input = (ct.c_int32 * len(values))(*values)
        self._output = (ct.c_int64 * len(values))()
        self._args = (rows, cols, OPERATORS.index(op), BOUNDARIES.index(boundary),
                      PATHS.index(path), self._input, self._output)
        self._apply = _library().stencil_apply

    def run(self):
        """Write the output buffer and return its common denominator."""
        scale = self._apply(*self._args)
        if scale <= 0:
            raise ValueError(f"native stencil failed with status {scale}")
        return scale

    def evaluate(self):
        """Evaluate and copy the resulting numerators to a Python list."""
        scale = self.run()
        return self._output[:], scale


def rollout(values, rows, cols, op, boundary, steps, path="auto"):
    """Iterate with exact common scaling and return a list of Fractions.

    The Python path accepts arbitrary integer magnitudes. Native paths require
    every input numerator, including intermediate ones, to fit in int32.
    """
    if type(steps) is not int or steps <= 0:
        raise ValueError("expected a positive step count")
    denominator = 1
    for _ in range(steps):
        if path == "python":
            values, scale = python_step(values, rows, cols, op, boundary)
        else:
            values, scale = NativeStep(values, rows, cols, op, boundary, path).evaluate()
        denominator *= scale
    return [Fraction(value, denominator) for value in values]
