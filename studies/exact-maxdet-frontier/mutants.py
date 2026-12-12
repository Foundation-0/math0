"""Deterministic black-box rejection tests for both certificate readers."""

from collections import Counter
from itertools import combinations
from pathlib import Path
import subprocess
import sys


ROOT = Path(__file__).resolve().parent


def line(fields):
    return (" ".join(fields) + "\n").encode("ascii")


def change(fields, i, value):
    result = fields.copy()
    result[i] = str(value)
    return line(result)


def grammar(mode, fields):
    raw = line(fields)
    for i in range(len(fields)):
        yield "omission", mode, line(fields[:i] + fields[i+1:])
    for data in (b"", b"\n", raw[:-1], raw + b"\n", raw + raw[:-1],
                 raw + b"0\n", raw + b" " + raw, b" " + raw,
                 raw[:-1] + b" \n", raw[:-1] + b" 0\n",
                 raw[:-1] + b"\r\n", raw[:-1] + b"\0\n",
                 raw[:-1] + b"\xff\n", b"0" * 32768 + b"\n",
                 raw.replace(b" ", b"  ", 1), raw.replace(b" ", b"\t", 1)):
        yield "framing", mode, data


def spellings(mode, fields, positions):
    for i in positions:
        token = fields[i]
        for value in ("0" + token, "+" + token, "-" + token, token + ".0",
                      token + "e0", token + "/1", token[:1] + "_" + token[1:]):
            yield "spelling", mode, change(fields, i, value)


def edits(mode, fields, field_index, category, values):
    for replacement in values:
        yield category, mode, change(fields, field_index, replacement)


def evidence():
    # Controls selected by content. The first two have identical determinant
    # and support, and different local signs.
    keys = ("15 6,3,2,2,2 -", "15 4,4,4,3 -", "11 3,3,1,1,1,1,1 -",
            "22 11,11 -", "22 11,11 0:1:-2,11:12:-2", "11 11 -",
            "11 5,1,1,1,1,1,1 -", "34 17,17 0:1:-2,17:18:-2")
    grams = {}
    with (ROOT / "data/gram.txt").open(encoding="ascii") as f:
        for row in f:
            fields = row.split()
            key = " ".join(fields[:3])
            if key in keys:
                grams[key] = fields
    rows = [grams[k] for k in keys]
    if rows[0][3:5] != rows[1][3:5] or [g[6] for g in rows[:2]] != ["H", "P"]:
        raise ValueError("missing equal-determinant controls")
    with (ROOT / "controls.txt").open(encoding="ascii") as f:
        signs = [x.split() for x in f]
    if [int(row[0]) for row in signs] != [15, 19, 22, 23, 27, 34]:
        raise ValueError("missing witness controls")
    return rows, signs


def gram_mutations(rows):
    h, p, four, ew, patch, odd, dyadic, edge = rows
    yield from grammar("gram", h)
    yield from spellings("gram", h, (0, 3))
    yield "omission", "gram", b"15\n"
    yield "omission", "gram", b"15 4,4,4,3 -\n"
    yield "omission", "gram", b"15 P\n"
    yield "omission", "gram", line(h[:-2])
    yield from edits("gram", h, 0, "order", [0, 14, 16, 59, 2**64 + 15])
    yield from edits("gram", h, 1, "partition",
                     ["-", "0", "6,3,2,2", "6,3,2,2,2,0", "6,3,2,2,2,1",
                      "3,6,2,2,2", "06,3,2,2,2", "6,+3,2,2,2",
                      "6,3,,2,2,2", "6,3,2,2,2,", "6,3,2,2,2.0"])
    yield from edits("gram", ew, 1, "partition", ["22", "10,12", "11,10,1"])
    yield from edits("gram", patch, 2, "structure",
                     ["-", "0:1:-2", "11:12:-2", "11:12:-2,0:1:-2",
                      "0:1:-2,0:1:-2,11:12:-2", "0:1:-2,11:12:-2,",
                      "0:0:-2,11:12:-2", "1:0:-2,11:12:-2", "0:22:-2",
                      "-1:1:-2", "0:1:-2,11:12:-02", "0:01:-2,11:12:-2",
                      "0:1:-2:0", "0:1:", "0:1", "0:1:22", "0:1:-22"])
    yield from edits("gram", ew, 2, "parity",
                     ["0:1:2", "0:11:0", "0:11:-0", "0:1:3", "0:1:4",
                      "0:11:2", "0:11:-2", "0:11:1"])
    yield from edits("gram", odd, 2, "parity", ["0:1:3", "0:1:1", "0:1:2"])
    # These transformations preserve determinant and local invariants.
    # They violate the prescribed parity normalization only.
    switch = ",".join(f"0:{j}:-3" for j in range(1, 11))
    yield "parity", "gram", change(odd, 2, switch)
    transposition = [11, *range(1, 11), 0, *range(12, 22)]
    move = []
    for i, j in combinations(range(22), 2):
        equal = transposition[i] // 11 == transposition[j] // 11
        if equal != (i // 11 == j // 11):
            move.append(f"{i}:{j}:{2 * equal}")
    yield "parity", "gram", change(ew, 2, ",".join(move))
    # A positive full determinant conceals two negative eigenvalues.
    yield "positivity", "gram", (
        b"11 11 0:1:-9,0:2:-9,1:2:-9,3:4:-9,3:5:-9,4:5:-9 "
        b"2348810240000 2,5,7 - N\n")
    for row in (h, four, edge):
        d = int(row[3])
        yield from edits("gram", row, 3, "determinant",
                         [d - 1, d + 1, d // 4, d * 4, d ^ (1 << 21)])
    yield from edits("gram", h, 3, "determinant", [0, 1, 10**128])
    yield from edits("gram", ew, 4, "support",
                     ["-", "0", "1,2,3,5,7", "2,3,3,5,7", "2,5,3,7",
                      "02,3,5,7", "2,3,+5,7", "2,3,5,7,", "2,3,7,25",
                      "2,3,5,7,11", "2,3,5,7,341550071728321",
                      "2,3,5,7,3825123056546413051", "2,3,5,7,18446744073709551616"])
    factors = ew[4].split(",")
    for i in range(len(factors)):
        yield "support", "gram", change(ew, 4, ",".join(factors[:i] + factors[i+1:]))
    for record in (h, p, four, ew, dyadic):
        for verdict in ("N", "D", "H", "P", "?", "-"):
            if verdict != record[6]:
                yield "verdict", "gram", change(record, 6, verdict)
    # All subsets of size two preserve global reciprocity and use real
    # divisors of 2 det G. Every wrong local sign vector must fail.
    for record in (h, p, four, ew):
        for a, b in combinations(record[4].split(","), 2):
            pair = f"{a},{b}"
            if record[5] != pair:
                yield "Hilbert", "gram", change(record, 5, pair)
    yield from edits("gram", dyadic, 5, "Hilbert",
                     ["2", "3", "3,2", "2,2,3", "2,3,5", "02,3", "2,3,", "-"])
    for x, y in ((h, p), (p, h)):
        yield "Hilbert", "gram", line(x[:5] + y[5:])
    yield "Hilbert", "gram", line(ew[:5] + ["-", "P"])


def sign_mutations(rows):
    first = rows[0]
    yield from grammar("sign", first)
    yield from spellings("sign", first, (0, 1))
    for raw in (b"15\n", b"1 1 +\n", b"2 1 +++-\n"):
        yield "omission", "sign", raw
    text = first[2]
    yield from edits("sign", first, 2, "alphabet",
                     ["-", text[1:], text + "+", text[:100] + "0" + text[101:],
                      text[:100] + "x" + text[101:], text.replace("-", "1")])
    for order, value, flat in rows:
        row = [order, value, flat]
        n = int(order)
        yield from edits("sign", row, 1, "scale",
                         [0, int(value)-1, int(value)+1, int(value) << (n-1)])
        for i in (n//2, n*n-1):
            flipped = flat[:i] + ("-" if flat[i] == "+" else "+") + flat[i+1:]
            yield "flip", "sign", change(row, 2, flipped)
        # A zero determinant claim cannot justify a singular sign array.
        yield "singular", "sign", line([order, "0", flat[:n] + flat[:n] + flat[2*n:]])


def run(command, mode, data, accept, label):
    result = subprocess.run(command + [mode, "-"], input=data, capture_output=True,
                            timeout=30, check=False)
    if accept:
        number = data.count(b"\n")
        wanted = f"{mode} verified {number}\n".encode()
        ok = result.returncode == 0 and result.stdout == wanted and not result.stderr
    else:
        err = result.stderr
        valid = ((b"check failed at line ",) if len(command) == 1 else
                 (f"{mode} line ".encode(), b"empty file\n"))
        ok = (result.returncode == 1 and not result.stdout and err.startswith(valid)
              and err.count(b"\n") == 1 and err.endswith(b"\n")
              and not any(word in err for word in (b"Sanitizer", b"runtime error",
                                                    b"Traceback", b"Warning")))
    if not ok:
        sys.exit(f"{label} {mode} failure exit={result.returncode} "
                 f"out={result.stdout[:200]!r} err={result.stderr[:400]!r}")


def main():
    if len(sys.argv) != 2:
        sys.exit("usage: mutants.py CHECK_BINARY")
    flags = ["-I", "-B"] + ["-O"] * sys.flags.optimize
    for option in sys.warnoptions:
        flags.extend(("-W", option))
    engines = {"Python": [sys.executable, *flags, str(ROOT / "check.py")],
               "C11": [str(Path(sys.argv[1]).resolve())]}
    grams, signs = evidence()
    # Transposition and a full row negation preserve absolute determinant.
    positive = list(signs)
    for order, value, text in signs:
        n = int(order)
        positive.append([order, value, "".join(text[i::n] for i in range(n))])
        neg = text[:n].translate(str.maketrans("+-", "-+")) + text[n:]
        positive.append([order, value, neg])
        # These two controls have zero cofactor at their first entry.
        if n in (22, 34):
            flip = "-" if text[0] == "+" else "+"
            positive.append([order, value, flip + text[1:]])
    for engine, command in engines.items():
        run(command, "gram", b"".join(map(line, grams)), True, engine)
        run(command, "sign", b"".join(map(line, positive)), True, engine)
    tests = list(gram_mutations(grams)) + list(sign_mutations(signs))
    if len({(m, data) for _, m, data in tests}) != len(tests) or len(tests) <= 100:
        sys.exit("duplicate or insufficient mutants")
    counts = Counter()
    for i, (category, mode, data) in enumerate(tests, 1):
        for engine, command in engines.items():
            run(command, mode, data, False, f"{engine} {category} #{i}")
        counts[mode] += 1
    print(f"controls={len(grams)+len(positive)} gram={counts['gram']} "
          f"sign={counts['sign']} rejected Python={len(tests)} C11={len(tests)}")


if __name__ == "__main__":
    main()
