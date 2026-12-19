"""Expand the verified integral certificates into local C kernel checks."""

from morse import require
from records import MODELS


def rows(record):
    cells = record["cells"]
    mask = [sum(1 << v for v in simplex) for simplex in cells]
    require(max(mask) < 1 << 13, "native label limit")
    d = [{} for _ in cells]
    for i, j, value in record["boundary"]:
        d[j][i] = value
    partner = {}
    for a, b in record["pairs"]:
        partner[a], partner[b] = b, a
    for b, simplex in enumerate(cells):
        # One column per possible vertex toggle, including the highest label.
        star = [0] * 13
        if b in partner:
            bit = mask[b] ^ mask[partner[b]]
            require(bit.bit_count() == 1, "expected a cover")
            star[bit.bit_length()-1] += 1
        yield "STAR", star, -1
        if b in partner:
            duplicate = [2 * x for x in star]
            yield "STAR", duplicate, 0
        for x in d[b]:
            for y in d[b]:
                row = [mask[x], mask[b], mask[y], mask[partner[x]] if x in partner else 0, 1]
                yield "STEP", row, -int(x != y and partner.get(b) == x)
        require(len(d[b]) <= 4, "native dimension limit")
        for a, face in enumerate(cells):
            if len(face) + 2 != len(simplex):
                continue
            left = [d[m].get(a, 0) for m in d[b]]
            right = list(d[b].values())
            row = left + [0] * (4 - len(left)) + right
            require(sum(x * y for x, y in zip(left, right)) == 0, "nonzero square")
            yield "SQUARE", row, 0


def header(data):
    fields = [data[name] for name in MODELS] + [step["after"] for step in data["cancellations"]]
    lines = [
        "static void named_fields(void)",
        "{",
        "    static const struct { enum Kernel k; uint32_t x[COLUMNS]; uint32_t expected; }",
        "    rows[] = {",
    ]
    for record in fields:
        for kernel, row, expected in rows(record):
            values = ", ".join("UINT32_MAX" if x == -1 else str(x) for x in row)
            result = "UINT32_MAX" if expected == -1 else str(expected)
            lines.append(f"        {{ {kernel}, {{ {values} }}, {result} }},")
    lines.extend([
        "    };",
        "    for (size_t j = 0; j < sizeof rows / sizeof rows[0]; ++j)",
        "        emit(rows[j].k, rows[j].x, rows[j].expected);",
        "}",
    ])
    return ("\n".join(lines) + "\n").encode("ascii")
