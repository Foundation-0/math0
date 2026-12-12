"""Deterministic, named mutations. Every edit must have exactly one target."""

from hashlib import sha256


def records(data):
    lines = data.splitlines(keepends=True)
    positions = {}
    gid = 0
    for i, line in enumerate(lines):
        tag, *values = line.split()
        if tag == b"GROUP":
            gid = int(values[0])
        key = (gid if tag.startswith(b"G") else 0, tag.decode())
        positions.setdefault(key, []).append(i)

    def edit(tag, col, value=None, *, g=0, at=0):
        i = positions[g, tag][at]
        fields = lines[i].split()
        if value is None:
            value = int(fields[col]) + 1
        fields[col] = str(value).encode()
        return b"".join(lines[:i] + [b" ".join(fields) + b"\n"] + lines[i+1:])

    def swap(tag, i, j, *, g=0):
        k = positions[g, tag][0]
        fields = lines[k].split()
        fields[i], fields[j] = fields[j], fields[i]
        return b"".join(lines[:k] + [b" ".join(fields) + b"\n"] + lines[k+1:])

    cases = {
        "version": edit("CERT", 1),
        "center": edit("GROUP", 4, g=3),
        "field": edit("GROUP", 5, g=6),
        "multiplication": edit("GMULT", 91, g=7, at=73),
        "power": edit("GPOWER", 5, g=3),
        "orbit": edit("GCLASS", -1, g=8, at=4),
        "degree": edit("GCHAR", 2, g=1, at=2),
        "imaginary-in-Z": edit("GCHAR", 5, g=1, at=2),
        "omega": edit("GCHAR", 7, g=4, at=1),
        "golden-ratio": edit("GCHAR", 5, g=6, at=1),
        "psl-quadratic": edit("GCHAR", 7, g=8, at=1),
        "gaussian": edit("GCHAR", 5, g=9, at=1),
        "class-product": edit("GCONST", -1, g=8, at=21),
        "d8-to-q8": edit("GFS", -2, -1, g=2),
        "q8-to-d8": edit("GFS", -2, 1, g=3),
        "complex-type": edit("GFS", 2, 1, g=8),
        "involution-count": edit("GFS", -1, g=6),
        "isomorphism-swap": swap("GISOM", 2, 3, g=8),
        "isomorphism-duplicate": edit("GISOM", 2, 1, g=8),
        "isomorphism-range": edit("GISOM", 1, 168, g=8),
        "shape": edit("YHOOK", 4, at=-1),
        "hook": edit("YHOOK", -3, at=-1),
        "hook-quotient": edit("YHOOK", -2, at=20),
        "plancherel": edit("YSUM", 3, at=7),
        "s6-character": edit("YCHAR", 7, at=23),
        "s6-kronecker": edit("YKRON", 5, -1, at=100),
        "s8-kronecker": edit("YKRON", -1, at=-1),
        "permutation": swap("YRSK", 3, 4),
        "insertion-label": edit("YRSK", 9, 0),
        "recording-label": edit("YRSK", -1, 7),
        "duplicate-label": edit("YRSK", 10, 1),
        "reflections": edit("MGROUP", 4, at=3),
        "secondary": edit("MGROUP", -1, at=5),
        "determinant": edit("MDET", -1, at=19),
        "series-a4": edit("MSERIES", 8, at=5),
        "series-binary": edit("MSERIES", -1, at=7),
        "jacobian": edit("MALT", -1),
        "binary-form": edit("MFORM", 7, at=2),
        "record-count": edit("END", 1),
        "empty": b"",
        "truncated": data[:-1],
        "duplicate-row": lines[0] + data,
        "trailing": data + b"x",
        "crlf": data.replace(b"\n", b"\r\n", 1),
        "nul": data.replace(b" ", b"\x00", 1),
        "extra-space": data.replace(b" ", b"  ", 1),
        "plus": edit("CERT", 1, "+1"),
        "leading-zero": edit("CERT", 1, "01"),
        "negative-zero": edit("GROUP", 5, "-0", g=1),
        "wide-max": edit("CERT", 1, (1 << 127) - 1),
        "wide-min": edit("CERT", 1, -(1 << 127)),
        "too-positive": edit("CERT", 1, 1 << 127),
        "too-negative": edit("CERT", 1, -(1 << 127) - 1),
        "long-number": edit("CERT", 1, "9" * 10000),
    }
    if len({sha256(x).digest() for x in [data, *cases.values()]}) != len(cases) + 1:
        raise ValueError("duplicate or ineffective record mutation")
    return cases


# (module, original fragment, replacement, expected rejection diagnostic).
# A result starting with '+' requires the mutant to accept a known-bad file.
PYTHON = (
    ("groups", "sum(d*d for d in degrees)", "sum(d for d in degrees)", "sum of squares"),
    ("groups", "row = total(scale(sizes[k],", "row = total(scale(1,", "row orthogonality"),
    ("groups", "exact(order, sizes[i]) *", "order *", "column orthogonality"),
    ("groups", "count < 0 or count", "count <= 0 or count", "Burnside structure constant"),
    ("groups", "result != [1, 1, 1, 1, -1]", "result != [1, 1, 1, 1, 1]",
     "quaternion indicator"),
    ("young", "row[-1] != degrees[i]", "row[0] != degrees[i]", "character degree"),
    ("young", "min(coeffs) < 0", "min(coeffs) <= 0", "negative Kronecker"),
    ("young", "diagonal[i] != d", "diagonal[i] != d * d", "RSK shape multiplicity"),
    ("molien", "len(reflections) != count", "len(reflections) != order", "reflection subgroup"),
    ("molien", "jac != -delta", "jac != delta", "simplex primary Jacobian"),
    ("molien", "108 * a ** 4", "107 * a ** 4", "degree-24 relation"),
    ("verify", "and self.stream.read(1)", "and self.stream.read(0)", "+trailing"),
    ("verify", "readline(len(record) + 1) != record", "readline(len(record) + 1).strip() != record.strip()",
     "+crlf"),
)

C = (
    ("groups", "square_sum == g->n", "square_sum == g->k", "sum of degree squares"),
    ("groups", "rows.a == (i == j ? g->n", "rows.a == (i == j ? g->k", "row orthogonality"),
    ("groups", "cols.a == norm", "cols.a == -norm", "column orthogonality"),
    ("groups", "check(k >= 0,", "check(k > 0,", "nonnegative class coefficient"),
    ("groups", "target = -1;", "target = 1;", "representation type"),
    ("young", "chi[i][count - 1] == degree", "chi[i][0] == degree", "MN identity column"),
    ("young", "multiplicity >= 0", "multiplicity > 0", "negative Kronecker"),
    ("young", "diagonal[i] == degree[i]", "diagonal[i] == pairs[i]", "RSK diagonal count"),
    ("molien", "reflections == m->reflections", "reflections == m->order", "reflection count"),
    ("molien", "add(delta, jac) == 0", "sub(delta, jac) == 0", "primary Jacobian"),
    ("molien", "&f4, 108", "&f4, 107", "degree-24 relation"),
    ("verify", "token == EOF", "token != 0", "+trailing"),
    ("verify", 'check(!negative, "negative zero")', 'check(token == \'0\', "negative zero")',
     "+negative-zero"),
)
