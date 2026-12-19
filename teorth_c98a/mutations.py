"""Negative controls for the two replays. Each test requires a specific rejection."""
from contextlib import redirect_stdout
from copy import deepcopy
from fractions import Fraction
from io import StringIO
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import check as a
import oracle as b


def reject(function, reason):
    try:
        with redirect_stdout(StringIO()):
            function()
    except ValueError as failure:
        if reason in str(failure):
            return
        raise
    raise RuntimeError("unexpected acceptance for " + reason)


def replace(node, i, value):
    node[i] = value


def main(work):
    source = HERE / "certificate.json"
    data = json.loads(source.read_bytes())
    table = HERE / "v96_c98a_record.dat"
    rows, clocks, cover = a.read(source)
    h = b.read_table(table)
    blocks = b.read_certificate(source)
    factor = b.exterior()
    path = work / "altered.json"
    passed = []

    def file_case(name, edit, left, right):
        copy = deepcopy(data)
        edit(copy["groups"], copy["orientation"], copy["leaves"])
        path.write_text(json.dumps(copy))
        reject(lambda: a.read(path), left)
        reject(lambda: b.read_certificate(path), right)
        passed.append(name)

    file_case("missing group", lambda r, t, c: r.pop(), "length", "group count")
    file_case("duplicate group", lambda r, t, c: replace(r, 1, r[0]),
              "duplicate subcell", "repeated square")
    file_case("outside square", lambda r, t, c: replace(r[0], 2, 32),
              "out of range", "support")
    file_case("transpose instead of representative", lambda r, t, c: replace(r[0], slice(2, 4), [7, 6]),
              "diagonal cell", "geometry")
    file_case("zero excess", lambda r, t, c: replace(r[0], 4, 0),
              "strictly positive", "nonpositive")
    file_case("negative excess", lambda r, t, c: replace(r[4], 4, -1),
              "strictly positive", "nonpositive")
    file_case("boolean height", lambda r, t, c: replace(r[0], 4, True),
              "group", "group fields")
    file_case("reversed order", lambda r, t, c: r.reverse(), "order", "geometry")
    file_case("changed direction", lambda r, t, c: replace(t, 20, t[20]^1),
              "order", "geometry")
    file_case("invalid direction", lambda r, t, c: replace(t, 7, 4), "clock", "clocks")
    file_case("missing mirror clock source", lambda r, t, c: t.pop(0),
              "length", "group count")
    file_case("gap", lambda r, t, c: c[0].pop(), "incomplete", "uncovered")
    file_case("equal area gap and overlap", lambda r, t, c: replace(c[0], 1, c[0][0]),
              "duplicate", "overlapping")
    file_case("nested leaf", lambda r, t, c: c[0].append([0, 0, 1]),
              "nested", "overlapping")
    file_case("negative coordinate", lambda r, t, c: replace(c[0][0], 0, -1),
              "dyadic", "leaf grid")
    file_case("non-dyadic", lambda r, t, c: replace(c[0][0], 2, 3), "dyadic", "leaf grid")
    file_case("depth overflow", lambda r, t, c: replace(c[0][0], 2, 64),
              "dyadic", "leaf grid")
    file_case("missing diagonal cover", lambda r, t, c: c[4].clear(), "root", "uncovered")

    path.write_text('{"G":32,' + source.read_text()[1:])
    reject(lambda: a.read(path), "duplicate key")
    reject(lambda: b.read_certificate(path), "duplicate key")
    passed.append("duplicate JSON key")

    path.write_bytes(table.read_bytes().replace(b"6065", b"6064", 1))
    reject(lambda: a.v.load_table(path), "SHA-256")
    reject(lambda: b.read_table(path), "exterior table")
    passed.append("modified table")

    bad = deepcopy(data)
    bad["groups"][4][4] += 1
    path.write_text(json.dumps(bad))
    reject(lambda: b.run(1, table, path), "excess sum")
    passed.append("misreported mass")

    scale = b.S
    try:
        b.S += Fraction(1, 10**14)
        reject(lambda: a.v.verify_exterior(a.PI, b.S), "exterior angular")
        reject(b.exterior, "exterior inequality")
    finally:
        b.S = scale
    passed.append("one scale tick too high")

    bad_rows, bad_blocks = deepcopy(rows), deepcopy(blocks)
    bad_rows[0][4] = 10**6
    p, _, leaves = bad_blocks[0]
    bad_blocks[0] = p, 10**6, leaves
    reject(lambda: a.v.check_line_loads(h, bad_rows, scale), "line load")
    reject(lambda: b.line_loads(h, bad_blocks), "line capacity")
    passed.append("line overload")

    # Bypass the order hash for the following mathematical controls.
    def angular(name, k, node, turn=0, changes=()):
        r, w = deepcopy(rows), deepcopy(blocks)
        for index, delta in changes:
            r[index][4] += delta
            p, e, ls = w[index]
            w[index] = p, e+delta, ls
        p, e, _ = w[k]
        w[k] = [(x, y, d^turn) for x, y, d in p], e, [node]
        reject(lambda: a.verify((r, k, clocks[k]^turn, [node])), "angular test")
        reject(lambda: b.group_task((k, h, w, factor)), "angular bound")
        passed.append(name)

    angular("unsplit parent", 61, [1, 0, 4])
    angular("reverse both clocks", 20, [31, 31, 32], turn=1)
    angular("mass-preserving transfer", 106, [31, 31, 32], changes=((4, -4), (105, 4)))

    # A mismatched mirror can have the correct support and area.
    bad = deepcopy(blocks)
    p, e, _ = bad[20]
    x, y, t = p[1]
    bad[20] = [p[0], (x, y, t^2)], e, [[31, 31, 32]]
    reject(lambda: b.group_task((20, h, bad, factor)), "mirror strip")
    passed.append("mirror uses representative clock")

    # A future square colliding with an earlier square must be rejected
    # before signed cancellation can mask the duplicate.
    bad = deepcopy(data)
    bad["groups"][106][:4] = bad["groups"][4][:4]
    path.write_text(json.dumps(bad))
    reject(lambda: a.read(path), "duplicate subcell")
    reject(lambda: b.read_certificate(path), "repeated square")
    passed.append("overlapping future subtraction")

    # Check the numerical pole guards independent of input validation.
    reject(lambda: b.sweep([], 0, 1), "pole at zero")
    passed.append("uncancelled pole at zero")
    reject(lambda: b.sweep([(1, 1, 1, 0, 0)], 1, 0), "pole at infinity")
    passed.append("uncancelled pole at infinity")

    for index, reason in enumerate(passed, 1):
        print(index, "rejected", reason)
    print("PASS", len(passed), "mutations")


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        main(Path(directory))
