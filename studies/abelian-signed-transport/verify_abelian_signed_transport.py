"""Exhaustive signed transport checks using only integer operations."""

from functools import lru_cache
from itertools import permutations


def check(condition, message):
    if not condition:
        raise ValueError(message)


def translations(rows, length, shear):
    """Use coordinates j*c + i*e with length*e = 0 and rows*c = shear*e."""
    size = rows * length
    e = tuple(v - v % length + (v + 1) % length for v in range(size))
    c = tuple(v + length if v + length < size else (v + shear) % length
              for v in range(size))
    check(all(e[c[v]] == c[e[v]] for v in range(size)), "translations disagree")
    return e, c


def step(state, e, c):
    return tuple(state[e[v]] if state[c[v]] > 0 else state[v]
                 for v in range(len(state)))


def sharpness(rows, length, shear):
    """A zero in an otherwise positive row stops a sweep of negative tags."""
    e, c = translations(rows, length, shear)
    start = tuple(v - length if length <= v < 2 * length else -(v + 1)
                  for v in range(rows * length))
    states = [start]
    for _ in range(2 * length - 1):
        states.append(step(states[-1], e, c))
    first = next((t for t in range(length) if states[t] == states[t + length]), None)
    check(first == length - 1, f"wrong onset at {(rows, length, shear)}")


@lru_cache(maxsize=None)
def variables(bits):
    """Bit m of word i stores bit i of m, for 0 <= m < 2**bits."""
    if bits == 0:
        return ()
    half = 1 << (bits - 1)
    return tuple(x | (x << half) for x in variables(bits - 1)) + (
        ((1 << half) - 1) << half,
    )


def exhaustive(rows, length, shear):
    """Check all sign choices in batches of at most 65536 parallel orbits."""
    e, c = translations(rows, length, shear)
    size = len(e)
    sites = range(size)
    bits = min(size, 16)
    full = (1 << (1 << bits)) - 1

    # Each row retains its own labels. Bits of the column record the source
    # within that row, so matching every tag implies equality for any values.
    tags = tuple(tuple(full if (v % length) >> i & 1 else 0 for v in sites)
                 for i in range((length - 1).bit_length()))
    for high in range(1 << (size - bits)):
        signs = variables(bits) + tuple(full if high >> i & 1 else 0
                                        for i in range(size - bits))
        planes = (signs,) + tags
        stay = [0] * rows
        move = [0] * rows
        for t in range(2 * length - 1):
            control = tuple(planes[0][u] for u in c)
            if t == length - 1:
                settled = planes
            if t >= length - 1:
                # A bit set in both words would witness conflicting speeds
                # in the same row during the purported periodic part.
                for v in sites:
                    wall = 0
                    for plane in planes:
                        wall |= plane[v] ^ plane[e[v]]
                    moving = wall & control[v]
                    move[v // length] |= moving
                    stay[v // length] |= wall ^ moving
            planes = tuple(tuple(p[v] ^ ((p[v] ^ p[e[v]]) & control[v])
                                 for v in sites) for p in planes)

        case = (rows, length, shear, high)
        check(planes == settled, f"period failed at {case}")
        check(not any(x & y for x, y in zip(stay, move)), f"mixed speeds at {case}")
    return 1 << size


def abelian():
    cases = [(g, length, k) for length in range(2, 19)
             for g in range(1, 18 // length + 1) for k in range(length)]
    check(len(cases) == 259, "incomplete small group census")
    # Include the identity shift, C2 x C12, C24 and C5 x C5.
    cases += [(1, 1, 0), (12, 2, 0), (12, 2, 1), (5, 5, 0)]
    starts = sum(exhaustive(*case) for case in cases)
    check(starts == 15_554_912 + 2 + 2 * (1 << 24) + (1 << 25), "start count")
    sharp = [case for case in cases if case[0] >= 2]
    for case in sharp:
        sharpness(*case)
    print(f"Abelian: {len(cases)} markings, {starts} tagged starts, "
          f"{len(sharp)} sharp witnesses")


def compose(p, q):
    return tuple(p[i] for i in q)


def a4_shifts():
    """Index the even permutations on four letters by 4*j + u."""
    identity = tuple(range(4))
    r = (0, 2, 3, 1)
    group = [tuple(x ^ u for x in p)
             for p in (identity, r, compose(r, r)) for u in range(4)]
    even = {p for p in permutations(identity)
            if sum(x > y for i, x in enumerate(p) for y in p[i + 1:]) % 2 == 0}
    check(set(group) == even and len(even) == 12, "wrong permutation group")

    def right(q):
        return tuple(group.index(compose(p, q)) for p in group)

    a = right(r)
    b = right((1, 0, 3, 2))
    c = compose(a, a)
    e = compose(b, c)
    unit = tuple(range(12))
    thirds = [p for p in map(right, group)
              if p != unit and compose(p, compose(p, p)) == unit]
    check(len(thirds) == 8 and all(p in thirds for p in (a, c, e)), "expected order 3")
    check(compose(e, c) != compose(c, e), "unexpected commutation")
    return a, b, e, c, thirds


def orbit(update, start):
    """Return the states up to the first repetition and the index it repeats."""
    seen = {}
    x = start
    while x not in seen:
        seen[x] = len(seen)
        x = update(x)
    return list(seen), seen[x]


def tagged_transients(thirds):
    """Distinct tags give the longest possible transient for each sign mask."""
    pairs = [(e, c) for e in thirds for c in thirds if compose(e, c) != compose(c, e)]
    check(len(pairs) == 48, "missing noncommuting pair")
    longest = 0
    for e, c in pairs:
        for m in range(1 << 12):
            tags = tuple(i + 1 if m >> i & 1 else -(i + 1) for i in range(12))
            _, onset = orbit(lambda x: step(x, e, c), tags)
            longest = max(longest, onset)
    check(longest == 8, "unexpected maximum for tagged transport")
    print(f"A4: {len(pairs)} ordered pairs, {len(pairs) << 12} tagged starts, "
          f"maximum G transient {longest}")


def nonabelian():
    a, b, e, c, thirds = a4_shifts()

    def original(x):
        return tuple(x[b[i]] if x[i] else x[a[i]] for i in range(12))

    def transport(x):
        return step(x, e, c)

    for update, witness, transient, period in (
        (original, 330, 9, 1),
        (transport, 431, 6, 3),
    ):
        longest = 0
        for m in range(1 << 12):
            states, onset = orbit(update, tuple((m >> i) & 1 for i in range(12)))
            longest = max(longest, onset)
            if m != witness:
                continue
            check((onset, len(states) - onset) == (transient, period), "wrong cycle")
            check(states[2] != states[5], "expected period test to fail")
            if update is original:
                # The frame changes by c at each step. Its iterates can
                # differ from those of the single transport map.
                frame = []
                shift = tuple(range(12))
                x = states[0]
                for _ in range(13):
                    frame.append(compose(x, shift))
                    shift = compose(c, shift)
                    x = original(x)
                check(all(frame[9]) and not any(all(x) for x in frame[:9]),
                      "wrong time to reach all ones in the moving frame")
                check(frame[9] == frame[12] and
                      all(frame[t] != frame[t + 3] for t in range(9)), "frame onset")
        check(longest == transient, f"wrong maximum for {update.__name__}")
    print("A4: 4096 starts per map, F and moving frame constant from 9 (330), "
          "G first repeats at 9 = 6 + 3 (431)")
    tagged_transients(thirds)


if __name__ == "__main__":
    abelian()
    nonabelian()
