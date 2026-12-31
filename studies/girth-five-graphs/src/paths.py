"""Check that paths of length one or two never share an unordered endpoint pair."""
import re
import sys
from pathlib import Path

# Independent transcription of (order, published bound, certified size).
EXPECTED = (
    (137,712,715), (138,719,724), (139,727,733), (140,735,742),
    (141,743,750), (142,752,759), (143,761,767), (144,770,776),
    (146,788,793), (147,797,802), (148,806,811), (149,815,820),
    (150,825,829), (151,834,838), (152,843,847), (153,853,856),
    (154,863,866), (155,872,875), (156,882,885), (157,892,894),
    (158,902,904), (159,912,914), (160,923,924), (164,951,953),
    (165,954,957), (166,957,961), (167,961,966), (168,965,970),
    (169,971,975), (170,978,980), (171,984,985)
)


def validate(blob, start, order, size):
    header = b"%d %d\n" % (order, size)
    if not blob.startswith(header, start):
        raise RuntimeError("unexpected order or size")
    pos = start + len(header)
    matrix = bytearray(order*order)
    neighbours = [[] for _ in range(order)]
    prior = 0
    pair = re.compile(rb"(0|[1-9][0-9]{0,2}) ([1-9][0-9]{0,2})\n")
    for _ in range(size):
        token = pair.match(blob, pos)
        if token is None:
            raise RuntimeError("edge syntax")
        x = int(token[1])
        y = int(token[2])
        pos = token.end()
        key = x*order + y
        if x >= y or y >= order or key <= prior:
            raise RuntimeError("endpoints or sequence")
        matrix[key] = 1
        neighbours[x].append(y)
        neighbours[y].append(x)
        prior = key
    if matrix.count(1) != size:
        raise RuntimeError("multiplicity")
    for line in neighbours:
        for i in range(1, len(line)):
            for j in range(i):
                loc = order*line[j] + line[i]
                if matrix[loc]:
                    raise RuntimeError("repeated path endpoints")
                matrix[loc] = 2
    # For endpoints still unmarked, find a neighbour two steps from the other end.
    for u, row in enumerate(neighbours):
        for v in range(u+1, order):
            if not matrix[u*order+v] and not any(
                matrix[x*order+v if x < v else v*order+x] == 2 for x in row
            ):
                raise RuntimeError("unsaturated graph")
    return pos, neighbours, matrix.count(2)


def unpack_proof(proof, order, neighbours):
    for kind, width in (("code", 128), ("table", 192)):
        entries = re.findall(r"^def " + kind + str(order) + r" : Nat := 0x([a-f0-9]+)$",
                             proof, re.MULTILINE)
        if len(entries) != 1:
            raise RuntimeError("missing definition")
        payload = int(entries[0], 16)
        for expected in neighbours:
            payload, word = divmod(payload, 2**width)
            decoded = []
            if kind == "code":
                word, degree = divmod(word, 256)
                for _ in range(degree):
                    word, who = divmod(word, 256)
                    decoded.append(who)
            else:
                while word:
                    first = word & -word
                    decoded.append(first.bit_length() - 1)
                    word -= first
            if word or decoded != expected:
                raise RuntimeError("different neighbour list in proof")
        if payload:
            raise RuntimeError("excess rows")


def main(args):
    if len(args) > 1:
        raise RuntimeError("one optional witness file")
    raw = Path(args[0] if args else "data/edges.txt").read_bytes()
    proof = Path("lean/Girth.lean").read_bytes().decode("utf8")
    if Path("data/claims.txt").read_bytes() != b"".join(b"%d %d %d\n" % r for r in EXPECTED):
        raise RuntimeError("ledger mismatch")
    cursor = paths = 0
    for vertices, old, new in EXPECTED:
        if old >= new:
            raise RuntimeError("no strict gain")
        cursor, lists, count = validate(raw, cursor, vertices, new)
        unpack_proof(proof, vertices, lists)
        paths += count
    if cursor != len(raw):
        raise RuntimeError("unexpected suffix")
    print("Verified", len(EXPECTED), "orders and", paths, "two-edge paths.")


if __name__ == "__main__":
    try:
        main(sys.argv[1:])
    except (RuntimeError, OSError, UnicodeError) as exc:
        sys.exit("Invalid graph file (" + str(exc) + ")")
