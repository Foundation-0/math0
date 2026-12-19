"""Enumerate every initially locked one-component spherical PD at sizes 9 through 11."""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from knotcert.diagram import bracket, inspect, jones, require
from knotcert.fox import fox_matrix
from knotcert.hard import _diagram, hard_cases, traces
from knotcert.seifert import _det


def chord_words(n):
    """Odd-even matchings up to dihedral action, with no monogon."""
    m = 2*n
    partner = [-1]*m

    def visit(i, least):
        if i == m:
            gaps = tuple((partner[j]-j) % m for j in range(0, m, 2))
            for direction in (-1, 1):
                for start in range(m):
                    if direction*(partner[start]-start) % m != least:
                        continue
                    for offset, gap in enumerate(gaps):
                        j = (start + direction*2*offset) % m
                        dist = direction*(partner[j]-j) % m
                        if dist < gap:
                            return
                        if dist > gap:
                            break
            yield tuple(partner)
            return
        for j in range(1, m, 2):
            if partner[j] >= 0 or (not i and j > n):
                continue
            distance = min((j-i) % m, (i-j) % m)
            if distance >= least:
                partner[i], partner[j] = j, i
                yield from visit(i+2, least if i else distance)
                partner[i] = partner[j] = -1
    yield from visit(0, 3)


def parity(partner):
    """Two unlinked chords have an even number of common interlacers."""
    rows = []
    for i in range(0, len(partner), 2):
        lo, hi = sorted([i, partner[i]])
        mask = 0
        for j in range(lo+1, hi):
            label = (partner[j] if j % 2 else j)//2
            mask ^= 1 << label
        for k, row in enumerate(rows):
            if not (mask >> k) & 1 and (row & mask).bit_count() % 2:
                return False
        rows.append(mask)
    return True


def rotations(partner):
    """One embedding per choice of signs, fixing one sign by reflection."""
    m = len(partner)
    n = m//2
    succ = [0]*(2*m)
    # Darts 2i and 2i+1 belong to the edge immediately after visit i.
    for mask in range(0, 1 << n, 2):
        for i in range(n):
            a = 2*partner[2*i] - 1
            b = (4*i - 1) % (2*m)
            c, d = a+1, 4*i
            if (mask >> i) & 1:
                b, d = d, b
            succ[a ^ 1], succ[b ^ 1], succ[c ^ 1], succ[d ^ 1] = b, c, d, a
        seen = bytearray(2*m)
        count = 0
        for h in range(2*m):
            if not seen[h]:
                count += 1
                while not seen[h]:
                    seen[h] = 1
                    h = succ[h]
        if count == n+2:
            yield tuple(-1 if (mask >> i) & 1 else 1 for i in range(n)), tuple(succ)


def assignments(partner, signs, succ):
    """Switch arbitrary crossing sets constant on each simple bigon/triangle."""
    n = len(signs)
    word = tuple(-(partner[j]//2+1) if j % 2 else j//2+1 for j in range(2*n))
    groups = list(range(n))
    seen = set()
    for h in range(4*n):
        face = []
        while h not in seen:
            seen.add(h)
            face.append(abs(word[((h+1)//2) % (2*n)])-1)
            h = succ[h]
        if 2 <= len(face) <= 3 and len(set(face)) == len(face):
            merge = {groups[i] for i in face}
            groups = [min(merge) if i in merge else i for i in groups]
    classes = sorted(set(groups))
    for flips in range(0, 1 << len(classes), 2):
        factors = [-1 if (flips >> classes.index(i)) & 1 else 1 for i in groups]
        w = tuple(x*factors[abs(x)-1] for x in word)
        s = tuple(x*y for x, y in zip(signs, factors))
        yield _diagram(w, s)


def canonical(pd):
    """Forget base point, direction, crossing names and both global reflections."""
    visits, = inspect(pd)["gauss"]
    keys = []
    for word in (visits, visits[::-1]):
        for i in range(len(word)):
            w = word[i:] + word[:i]
            relabel = {}
            sign = pd[abs(w[0])-1][0]
            keys.append(tuple((relabel.setdefault(abs(x), len(relabel)), x*w[0] > 0,
                               pd[abs(x)-1][0]*sign) for x in w))
    return min(keys)


def eleven():
    """Verify extra 11-crossing traces. Each row starts from the locked word."""
    from knotcert.hard import _moves, _step

    cases = []
    lines = Path(__file__).with_name("hard11.txt").read_text(encoding="ascii").splitlines()
    for line in lines:
        tokens = line.split()
        word = tuple(map(int, tokens[:22]))
        require(len(tokens[22]) == 11 and set(tokens[22]) == {"+", "-"}, "crossing signs")
        signs = tuple(1 if x == "+" else -1 for x in tokens[22])
        require(not list(_moves(word, signs)), "unlocked start")
        cases.append(_diagram(word, signs))
        for field in tokens[23:]:
            move = tuple(map(int, field.split(",")))
            if len(move) != 5:
                word = _step(word, signs, move)
                continue
            a, b, s, over, reverse = move
            require(0 <= a < b <= len(word) and abs(s) == 1 and
                    {over, reverse} <= {0, 1}, "invalid insertion")
            i = len(signs)+1
            top = (i, i+1) if over else (-i, -i-1)
            bottom = tuple(-x for x in (top[::-1] if reverse else top))
            expanded = word[:a] + top + word[a:b] + bottom + word[b:]
            signs += (s, -s)
            require(_step(expanded, signs, (i, i+1)) == word, "invalid increase")
            word = expanded
        require(not word, "incomplete 11-crossing trace")
    require(len(cases) == 66, "11-crossing proof count")
    return cases


def census(n):
    found = set()
    tested = planar = unit = 0
    for code in chord_words(n):
        tested += 1
        if not parity(code):
            continue
        for signs, succ in rotations(code):
            planar += 1
            for pd in assignments(code, signs, succ):
                matrix = fox_matrix(pd, 0)
                if abs(_det([row[:-1] for row in matrix[:-1]])) != 1:
                    continue
                unit += 1
                if jones(bracket(pd), sum(row[0] for row in pd)) == {0: 1}:
                    found.add(canonical(pd))
    cases = eleven() if n == 11 else hard_cases().values()
    known = [canonical(pd) for pd in cases if len(pd) == n]
    require(len(known) == len(found) and set(known) == found, "locked census mismatch")
    print(f"n={n} matchings={tested} planar={planar} unit_det={unit} locked_unknots={len(found)}")


if __name__ == "__main__":
    traces()
    require(sys.argv[1:] in ([], ["--eleven"]), "usage: census.py [--eleven]")
    for size in ((9, 10, 11) if len(sys.argv) == 2 else (9, 10)):
        census(size)
