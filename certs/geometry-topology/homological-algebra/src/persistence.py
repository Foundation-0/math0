"""Sparse, exact filtered chains. Column j is a mapping from row to scalar."""

from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
from typing import Iterable


@dataclass(frozen=True)
class Cell:
    name: str
    degree: int
    time: int | Fraction
    faces: tuple[tuple[str, int | Fraction], ...] = ()


def reduce_bits(columns: list[int]) -> list[int]:
    """Uncleared left-to-right F2 oracle. Bit i represents row i."""
    owners = {}
    result = []
    for j, original in enumerate(columns):
        if type(original) is not int or original < 0 or original.bit_length() > j:
            raise ValueError("expected strictly upper triangular bit columns")
        x = original
        while x:
            pivot = x.bit_length() - 1
            if pivot not in owners:
                owners[pivot] = x
                break
            x ^= owners[pivot]
        result.append(x)
    return result


def _add(target, column, multiplier, field):
    for i, value in column.items():
        new = target.get(i, 0) + multiplier * value
        if field == "F2":
            new %= 2
        if new:
            target[i] = new
        else:
            target.pop(i, None)


def _product(matrix, column, field):
    result = {}
    for k, value in column.items():
        _add(result, matrix[k], value, field)
    return result


def boundary(cells: list[Cell], field: str) -> list[dict]:
    """Check face order, grading and d^2 in the indicated field."""
    if field not in ("Q", "F2"):
        raise ValueError("unknown field")
    indices = {}
    matrix = []
    for j, cell in enumerate(cells):
        if type(cell.name) is not str or not cell.name or cell.name in indices:
            raise ValueError("missing or duplicate label")
        if type(cell.degree) is not int or cell.degree < 0:
            raise ValueError("invalid degree")
        if type(cell.time) not in (int, Fraction) or (j and cell.time < cells[j - 1].time):
            raise ValueError("invalid filtration")
        column = {}
        seen = set()
        for face, value in cell.faces:
            if face not in indices or face in seen:
                raise ValueError("duplicate or missing earlier face")
            seen.add(face)
            i = indices[face]
            if cells[i].degree + 1 != cell.degree:
                raise ValueError("boundary does not lower degree by one")
            if type(value) not in (int, Fraction) or not value:
                raise ValueError("expected nonzero exact coefficient")
            q = Fraction(value)
            if field == "F2":
                if q.denominator % 2 == 0:
                    raise ValueError("even denominator in F2")
                q = q.numerator % 2
            if q:
                column[i] = q
        if _product(matrix, column, field):
            raise ValueError("boundary squared is nonzero")
        matrix.append(column)
        indices[cell.name] = j
    return matrix


def encode(matrix):
    return [[[i, str(col[i])] for i in sorted(col)] for col in matrix]


def decode(encoded, size, field):
    """Require sorted unique rows and canonical nonzero coefficients."""
    if type(encoded) is not list or len(encoded) != size:
        raise ValueError("column count")
    result = []
    for pairs in encoded:
        if type(pairs) is not list:
            raise ValueError("expected sparse column")
        col = {}
        previous = -1
        for pair in pairs:
            if type(pair) is not list or len(pair) != 2:
                raise ValueError("malformed entry")
            row, value = pair
            if type(row) is not int or not previous < row < size or type(value) is not str:
                raise ValueError("invalid row or coefficient type")
            if field == "F2" and value != "1":
                raise ValueError("non-unit F2 coefficient")
            try:
                numerator, _, denominator = value.partition("/")
                q = Fraction(int(numerator), int(denominator or "1"))
            except (ValueError, ZeroDivisionError) as exc:
                raise ValueError("invalid fraction") from exc
            if not q or str(q) != value:
                raise ValueError("noncanonical coefficient")
            col[row] = q if field == "Q" else 1
            previous = row
        result.append(col)
    return result


def _intervals(cells, low):
    deaths = {i: j for j, i in enumerate(low) if i >= 0}
    bars = []
    for i, pivot in enumerate(low):
        if pivot < 0:
            j = deaths.get(i)
            bars.append([cells[i].degree, i, j, str(cells[i].time),
                         None if j is None else str(cells[j].time)])
    return bars


def certify(cells, field):
    """Produce a unit upper change of basis V, R = dV, pivots and bars."""
    reduced = boundary(cells, field)
    one = Fraction(1) if field == "Q" else 1
    basis = [{j: one} for j in range(len(cells))]
    owners = {}
    low = []
    for j, column in enumerate(reduced):
        while column:
            i = max(column)
            if i not in owners:
                owners[i] = j
                break
            k = owners[i]
            scale = -column[i] / reduced[k][i] if field == "Q" else 1
            _add(column, reduced[k], scale, field)
            _add(basis[j], basis[k], scale, field)
        low.append(max(column, default=-1))
    return {"V": encode(basis), "R": encode(reduced), "low": low,
            "bars": _intervals(cells, low)}


def verify(cells, field, cert):
    """Check the equations without replaying the producer's pivot choices."""
    if type(cert) is not dict or set(cert) != {"V", "R", "low", "bars"}:
        raise ValueError("persistence fields")
    matrix = boundary(cells, field)
    n = len(matrix)
    basis = decode(cert["V"], n, field)
    reduced = decode(cert["R"], n, field)
    low = cert["low"]
    if type(low) is not list or len(low) != n or any(type(x) is not int for x in low):
        raise ValueError("invalid pivot vector")
    death = [None] * n
    for j, v in enumerate(basis):
        if v.get(j) != 1 or max(v) != j:
            raise ValueError("basis must be unit upper triangular")
        if any(cells[k].degree != cells[j].degree for k in v):
            raise ValueError("basis mixes degrees")
        if _product(matrix, v, field) != reduced[j]:
            raise ValueError("R differs from boundary times V")
        pivot = max(reduced[j], default=-1)
        if low[j] != pivot:
            raise ValueError("wrong pivot")
        if pivot >= 0:
            if death[pivot] is not None:
                raise ValueError("duplicate pivot")
            if low[pivot] != -1:
                raise ValueError("death pivot is not a birth")
            death[pivot] = j
    bars = cert["bars"]
    if type(bars) is not list or len(bars) != low.count(-1):
        raise ValueError("interval count")
    births = (i for i, r in enumerate(reduced) if not r)
    for bar, i in zip(bars, births, strict=True):
        end = death[i]
        ref = [cells[i].degree, i, end, str(cells[i].time),
               str(cells[end].time) if end is not None else None]
        if (type(bar) is not list or bar != ref or
                any(type(a) is not type(b) for a, b in zip(bar, ref))):
            raise ValueError("incorrect interval")


def _ordered(cells: Iterable[Cell]) -> list[Cell]:
    return sorted(cells, key=lambda c: (c.time, c.degree, c.name))


def rips(points):
    """Full Vietoris–Rips complex for a small rational L1 point cloud."""
    if points and (not points[0] or any(len(p) != len(points[0]) for p in points)):
        raise ValueError("point dimensions")
    if any(type(x) not in (int, Fraction) for p in points for x in p):
        raise ValueError("expected exact coordinates")
    distances = {(i, j): sum(abs(x - y) for x, y in zip(points[i], points[j]))
                 for i, j in combinations(range(len(points)), 2)}

    def label(vertices):
        return ",".join(map(str, vertices))

    cells = []
    for size in range(1, len(points) + 1):
        for s in combinations(range(len(points)), size):
            time = max((distances[pair] for pair in combinations(s, 2)), default=0)
            faces = tuple((label(s[:i] + s[i + 1:]), (-1) ** i)
                          for i in range(size)) if size > 1 else ()
            cells.append(Cell(label(s), size - 1, time, faces))
    return _ordered(cells)


def cubical(values):
    """Rectangular lower-star filtration using the maximum over vertices."""
    if not values or not values[0] or any(len(row) != len(values[0]) for row in values):
        raise ValueError("expected rectangular grid")
    if any(type(x) not in (int, Fraction) for row in values for x in row):
        raise ValueError("expected exact heights")
    cells = []
    for y, row in enumerate(values):
        for x, h in enumerate(row):
            p = f"{x},{y}"
            left = f"{x - 1},{y}"
            below = f"{x},{y - 1}"
            cells.append(Cell("v" + p, 0, h))
            if x:
                cells.append(Cell("h" + p, 1, max(h, row[x - 1]),
                                  (("v" + p, 1), ("v" + left, -1))))
            if y:
                cells.append(Cell("u" + p, 1, max(h, values[y - 1][x]),
                                  (("v" + p, 1), ("v" + below, -1))))
            if x and y:
                t = max(h, row[x - 1], values[y - 1][x], values[y - 1][x - 1])
                cells.append(Cell("s" + p, 2, t, (("h" + below, 1), ("u" + p, 1),
                                                  ("h" + p, -1), ("u" + left, -1))))
    return _ordered(cells)
