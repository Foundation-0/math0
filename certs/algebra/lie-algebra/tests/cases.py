"""One-site mutations. Source replacements must match exactly once."""

def records(data):
    lines = data.splitlines(keepends=True)
    cases = {
        "empty": b"", "truncated": data[:-1], "tail": data + b"x",
        "nul": data + b"\x00", "oversize": data + b"x" * (256 * 1024),
        "duplicate": lines[0] + data, "crlf": data.replace(b"\n", b"\r\n", 1),
        "I2(5) inserted": lines[0] + b"PAIR 5 0 -1 1\n" + b"".join(lines[1:]),
    }
    for name, value in (
        ("leading zero", "01"), ("negative zero", "-0"), ("plus", "+1"),
        ("extra delimiter", " 1"), ("tab", "1\t"), ("long token", "9" * 5000),
        ("max", str(2**127 - 1)), ("min", str(-(2**127))),
        ("high overflow", str(2**127)), ("low overflow", str(-(2**127) - 1)),
    ):
        cases[name] = b"LIE " + value.encode() + b"\n" + b"".join(lines[1:])

    def edit(name, family, tag, field, replacement, occurrence=0):
        current = None
        for i, line in enumerate(lines):
            fields = line.split()
            if fields[0] == b"TYPE":
                current = fields[1].decode()
            if current != family or fields[0].decode() != tag:
                continue
            if occurrence:
                occurrence -= 1
                continue
            copy = lines.copy()
            if replacement is None:
                del copy[i]
            else:
                fields[field] = str(replacement).encode()
                copy[i] = b" ".join(fields) + b"\n"
            cases[name] = b"".join(copy)
            return
        raise ValueError(f"missing mutation site for {name}")

    edit("false integrality", None, "PAIR", -1, 1, 1)
    edit("wrong order", None, "PAIR", 1, 4, 1)
    edit("det", "A4", "TYPE", 3, 4)
    edit("double bond", "A2", "CARTAN", 2, -2)
    edit("scale", "B3", "SCALE", 1, 1)
    edit("pivot", "C3", "MINORS", -1, 0)
    edit("inverse", "A1", "ADJ", 1, 2)
    edit("affine A", "AffA2", "NULL", -1, 2)
    edit("affine E", "AffE8", "NULL", 6, 5)
    edit("hyperbolic", "E10", "PIVOT", 1, 1)
    edit("dual number", "B3", "SYSTEM", -1, 6)
    edit("drop F4 root", "F4", "ROOT", 0, None, 13)
    edit("drop E8 root", "E8", "ROOT", 0, None, 120)
    edit("root coordinate", "G2", "ROOT", 1, -2)
    edit("root length", "G2", "ROOT", 3, 2)
    edit("coroot", "G2", "ROOT", -1, 3)
    edit("deletion", "E10", "DELETIONS", 1, 1)
    edit("dominant", "E8", "DOMINANT", 2, 249)
    edit("summand weight", "E8", "DOMINANT", -1, 0)
    edit("root bound", "A4", "ROOT", 1, -9)
    edit("highest", "A4", "HIGHEST", 1, 2)
    edit("killing", "B3", "KILLING", 1, 21)
    edit("triality", "D4", "TRIALITY", 1, 3)
    edit("kissing", "E8", "KISSING", 1, 241)
    edit("braid", "G2", "BRAID", 2, 5)
    edit("coxeter", "F4", "COXETER", -1, 3)
    edit("polynomial", "E8", "POLY", 2, -1)
    edit("exponent", "D4", "EXPONENTS", 3, 4)
    edit("longest", "A4", "WORD", 1, 2)
    edit("opposition", "E6", "OPPOSITION", 1, 1)
    edit("dimension", "E8", "DIM", 1, 247)
    edit("highest label", "E6", "DIM", 2, 0)
    edit("Casimir", "G2", "DIM", -1, 0)
    edit("negative count", "A4", "TABLE", -1, -1)
    edit("table bound", "E8", "TABLE", -1, 3876, 1)
    edit("weight range", "A4", "WEIGHT", 1, 9)
    edit("zero multiplicity", "F4", "WEIGHT", -1, 0)
    edit("weight omitted", "E7", "WEIGHT", 0, None, 18)
    edit("wrong summand", "E8", "TENSOR", -2, 5)
    edit("wrong coefficient", "F4", "TENSOR", -1, 2)
    edit("dual omitted", "E6", "TENSOR", 2, 1)
    edit("theorem count", "E10", "END", 1, 110)
    edit("record count", "E10", "END", 2, 4062)
    zero = b"WEIGHT 0 0 0 0 0 0 0 0 "
    cases["248 to 247"] = data.replace(zero + b"8\n", zero + b"7\n")
    cases["3875 zero"] = data.replace(zero + b"35\n", zero + b"34\n")
    # Preserve both dimension and Weyl invariance by redistributing an orbit.
    start = data.index(b"TABLE 2 2401\n")
    end = data.index(b"TENSOR ", start)
    block = data[start:end].replace(
        b" 7\n", b" 6\n").replace(zero + b"35\n", zero + b"275\n")
    if block.count(b" 6\n") != 240 or zero + b"275\n" not in block:
        raise ValueError("missing E8 orbit")
    cases["orbit transfer"] = data[:start] + block + data[end:]
    if len(set(cases.values()) | {data}) != len(cases) + 1:
        raise ValueError("duplicate or ineffective mutation")
    return cases


# The fourth field, when present, names an invalid input that a weakened
# verifier must now accept. Other edits must reject the valid input cleanly.
PYTHON_EDITS = (
    ("verify", "if raw != line:", 'if raw != line and tag != "KILLING":', "killing"),
    ("verify", "not source.read(1)", "len(source.read(1)) <= 1", "tail"),
    ("cartan", "min(d) > 0", "min(d) > 1"),
    ("cartan", "pivot > 0 and det", "pivot < 0 and det"),
    ("cartan", "det == -1 and pivot < 0", "det == -1 and pivot > 0"),
    ("geometry", "len(roots) < count", "len(roots) < count - 1"),
    ("geometry", 'rem == 0, "nonintegral Cartan integer"', 'rem != 0, "nonintegral Cartan integer"'),
    ("geometry", "2 * s.dual * max(s.d)", "s.dual * max(s.d)"),
    ("geometry", "min(weights) > 0", "min(weights) > 6"),
    ("geometry", "(i == target)", "(i < target)"),
    ("geometry", "len(automorphisms) == 6", "len(automorphisms) == 3"),
    ("reps", "remainder or dimension <= 0", "remainder or dimension <= 5"),
    ("reps", "if delta <= 0:", "if delta >= 0:"),
    ("reps", "k * norm) <= deficit", "k * norm) < deficit"),
    ("reps", "x and table.get(_lower(mu, simple, x)) != m", "x and table.get(_lower(mu, simple, x)) == m"),
    ("reps", "expected[(0,) * 8] = 35", "expected[(0,) * 8] = 34"),
    ("reps", "signed = -signed", "signed = signed"),
    ("reps", "trace != size *", "trace == size *"),
)

C_EDITS = (
    ("main", "pos == length", "pos <= length", "tail"),
    ("main", "want(y == 0);", "want(1);", "false integrality"),
    ("roots", "sum == (i == j ? s->det : 0)", "sum >= -1024", "inverse"),
    ("roots", 'sum == 0, "affine kernel"', 'sum <= 64, "affine kernel"', "affine E"),
    ("roots", "previous == 4", "previous == 3"),
    ("roots", "last > 0", "last > 2"),
    ("roots", "count == 6", "count == 5"),
    ("roots", "coeff[j] > 0", "coeff[j] > 6"),
    ("roots", "common == 1", "common == 0"),
    ("roots", "is_identity(&w, n) == (k == m)", "is_identity(&w, n) != (k == m)"),
    ("roots", "sum * 2 == s->nr", "sum * 3 == s->nr"),
    ("roots", "ht > 0) {", "ht < 0) {"),
    ("reps", "den == 1 && num > 0", "den != 1 && num > 0"),
    ("reps", "multiplicity(s, t, tmp) == w->m", "multiplicity(s, t, tmp) != w->m"),
    ("reps", "rhs / gap == w->m", "rhs / gap != w->m"),
    ("reps", "outer == 2160", "outer == 2159"),
    ("reps", "sign = -sign;", "sign = 1;"),
    ("reps", "trace == mul(dim, sum)", "trace != mul(dim, sum)"),
)
