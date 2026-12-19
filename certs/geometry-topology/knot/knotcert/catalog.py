"""Small diagrams from even partners of odd Gauss visits, rotations and braids."""
from .collision import CONWAY_WORD, mutate
from .diagram import braid, require
from .hard import hard_cases

# Each even partner is encoded by half its label. '+' places over-in at
# port 1 before any crossing changes. Bit zero changes the first crossing.
DOWKER = """
3_1   231       +++        0
4_1   2341      +-+-       0
5_1   34512     +++++      0
5_2   24513     +++++      0
6_1   246513    +-++-+     0
6_2   245613    +-++-+     0
6_3   245163    ++-+--     0
7_1   4567123   +++++++    0
7_2   2576143   +++++++    0
7_3   3567124   +++++++    0
7_4   3567214   +++++++    0
7_5   2567143   +++++++    0
7_6   2461735   ++++-+-    0
7_7   2456173   +-+--+-    0
8_1   25876143  +-+++-++   0
8_2   25678134  +-+++-++   0
8_3   36587214  +--++--+   0
8_4   35687214  +--++--+   0
8_5   34617825  ++-+++-+   0
8_6   25786143  +-+++-++   0
8_7   25671834  ++--+---   0
8_8   24618735  ++-+----   0
8_9   35678214  +--++--+   0
8_10  24617835  ++-+----   0
8_11  25678143  +-+++-++   0
8_12  24751836  +-++--+-   0
8_13  25671843  ++--+---   0
8_14  24571836  +-++-+++   0
8_15  24617385  ++++++++   0
8_16  34762815  +-+---+-   0
8_17  34672815  +--+-+-+   0
8_18  34567812  +-+-+-+-   0
8_20  24617385  ++++++++   11
8_21  24617385  ++++++++   36
10_132 246183A957 ++++++++++ 11
10_129 2471893A65 ++++++++++ 79
"""


def dowker(code, signs, mask):
    n = len(code)
    require(sorted(int(c, 16) for c in code) == list(range(1, n+1)), "even partners")
    require(len(signs) == n and set(signs) <= set('+-') and 0 <= mask < 1 << n, "DT signs")
    rows = []
    for i, (c, sign) in enumerate(zip(code, signs)):
        a, b = 2*i+1, 2*int(c, 16)
        s = 1 if sign == '+' else -1
        u, v = a+1, b % (2*n)+1
        if mask >> i & 1:
            a, u, b, v, s = b, v, a, u, -s
        rows.append((s, a, b if s > 0 else v, u, v if s > 0 else b))
    return tuple(rows)


BRAIDS = {
    '0_1': (1, ()),
    '8_19': (3, (1, 2)*4),
    'Hopf': (2, (1, 1)),
    'Whitehead': (3, (1, -2, 1, -2, -2)),
    'Borromean': (3, (1, -2)*3),
    'Unlink3': (3, ()),
    '11n34': (4, CONWAY_WORD),
}


def catalog():
    rows = {name: (dowker(code, signs, int(mask)), 0, 0, ())
            for name, code, signs, mask in map(str.split, DOWKER.strip().splitlines())}
    for name, (width, word) in BRAIDS.items():
        rows[name] = (*braid(width, word), width, word)
    rows['11n42'] = (mutate(rows['11n34'][0]), 0, 0, ())
    rows.update((name, (pd, 0, 0, ())) for name, pd in hard_cases().items())
    census = [f'{n}_{i}' for n, count in enumerate((1, 0, 0, 1, 1, 2, 3, 7, 21))
              for i in range(1, count+1)]
    return {name: rows[name] for name in dict.fromkeys(census+list(rows))}
