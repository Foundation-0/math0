#!/usr/bin/env python3
"""Replay the Bronze Dial scheduling proofs and finite witnesses with integers and rationals."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import accumulate, combinations, permutations, product
from math import comb, isqrt
from random import Random


def require(condition, message):
    if not condition:
        raise ValueError(message)


def ceil_div(n, d):
    return (n + d - 1) // d


def schedules(word, cap):
    """Factor a buffer word into nonempty beats with distinct buffer names."""
    if not word:
        yield ()
        return
    used = set()
    for size, letter in enumerate(word[:cap], 1):
        if letter in used:
            break
        used.add(letter)
        for tail in schedules(word[size:], cap):
            yield (size,) + tail


def conflict_intervals(word, cap):
    # Each forbidden block must contain a cut. Supersets are redundant.
    intervals = set()
    for start in range(len(word)):
        used = set()
        for stop in range(start, len(word)):
            if word[stop] in used or stop - start == cap:
                intervals.add((start + 1, stop))
                break
            used.add(word[stop])
    return sorted(
        (a, b) for a, b in intervals
        if not any(a <= c <= d <= b and (a, b) != (c, d) for c, d in intervals)
    )


def interval_bound(word, cap):
    end = count = 0
    for left, right in sorted(conflict_intervals(word, cap), key=lambda span: span[1]):
        if left > end:
            end = right
            count += 1
    return 1 + count


def determinant(matrix):
    if len(matrix) == 1:
        return matrix[0][0]
    return sum(
        (-1) ** col * value * determinant([row[:col] + row[col + 1:] for row in matrix[1:]])
        for col, value in enumerate(matrix[0]) if value
    )


def check_buffers():
    cases = 0
    for n, buffers, a, b in product(range(1, 13), range(1, 9), range(1, 5), range(1, 9)):
        reads, writes, batched_finishes = [], [], []
        for i in range(n):
            release = writes[i - buffers] + b if i >= buffers else 0
            reads.append(max(writes[-1] if i else 0, release))
            writes.append(reads[-1] + a)
            free = batched_finishes[i - buffers] if i >= buffers else 0
            batched_finishes.append(free + a + b)
        first = writes[-1] + b
        batches = ceil_div(n, buffers)
        require(first == max(n * a + b, batches * (a + b) + ((n - 1) % buffers) * a),
                ("asymmetric first", n, buffers, a, b))
        require(batched_finishes[-1] == batches * (a + b), ("asymmetric batches", n, buffers, a, b))
        at_serial_bound = n <= buffers or buffers * a >= a + b
        require((first == n * a + b) == at_serial_bound, ("critical buffer", n, buffers, a, b))
        cases += 1
    require(cases == 3072, "buffer sweep size")
    a, b, n = 1, 8, 16
    first_double = max(n * a + b, ceil_div(n, 4) * (a + b) + ((n - 1) % 4) * a)
    require((ceil_div(n, 2) * (a + b), first_double, ceil_div(n, 4) * (a + b)) == (72, 39, 36),
            "asymmetric doubling witness")

    for letters, size in (("AAAABBBB", 70), ("AABBCCDD", 2520)):
        words = set(permutations(letters))
        require(len(words) == size, "interval sweep size")
        for word in sorted(words):
            for cap in (2, 4, len(word)):
                require(min(map(len, schedules(word, cap))) == interval_bound(word, cap),
                        ("interval packing", word, cap))
    word = "ABCDABCD"
    matrix = [[int(a <= cut <= b) for cut in range(1, len(word))]
              for a, b in conflict_intervals(word, 4)]
    for size in range(1, min(len(matrix), len(word) - 1) + 1):
        for rows in combinations(matrix, size):
            for cols in combinations(range(len(word) - 1), size):
                require(abs(determinant([[row[c] for c in cols] for row in rows])) <= 1, "interval minor")
    cycle = [[int(j in (i, (i + 1) % 5)) for j in range(5)] for i in range(5)]
    require(abs(determinant(cycle)) == 2, "C5 determinant")
    half = [Fraction(1, 2)] * 5
    require(all(sum(x * y for x, y in zip(row, half)) == 1 for row in cycle)
            and all(sum(x * y for x, y in zip(col, half)) == 1 for col in zip(*cycle)), "C5 LP certificate")
    cover = min(sum(bits) for bits in product((0, 1), repeat=5)
                if all(sum(x * y for x, y in zip(row, bits)) >= 1 for row in cycle))
    require(sum(half) == Fraction(5, 2) < cover == 3, "C5 gap")
    for n, buffers in product(range(1, 17), range(1, 9)):
        word = tuple(lane for start in range(0, n, buffers)
                     for lane in tuple(range(min(buffers, n - start))) * 2)
        require(interval_bound(word, buffers) == 2 * ceil_div(n, buffers), ("buffer parity", n, buffers))
    require(2 * ceil_div(6, 4) == 4 > ceil_div(12, 4) == 3, "strict buffer parity")
    print("Buffers: 3,072 asymmetric cases, parity 4 > 3, interval TU and C5 gap 5/2 < 3.")


def split_ports(n, buffers, latency, ports, order):
    """Place each issue at its first legal beat for the supplied issue order."""
    reads, writes = [], []
    finish = 0
    for op in order:
        if op == "R":
            i = len(reads)
            capacity = reads[i - ports] + 1 if i >= ports else 0
            release = writes[i - buffers] + 1 if i >= buffers else 0
            finish = max(finish, capacity, release)
            reads.append(finish)
        else:
            i = len(writes)
            capacity = writes[i - ports] + 1 if i >= ports else 0
            finish = max(finish, capacity, reads[i] + latency)
            writes.append(finish)
    require(len(writes) == len(reads) == n, "issue order length")
    return writes[-1] + 1


def batch_order(n, buffers):
    return "".join("R" * min(buffers, n - start) + "W" * min(buffers, n - start)
                   for start in range(0, n, buffers))


def retime(n, buffers, latency, ports):
    reads, writes = [], []
    for i in range(n):
        read_port = reads[i - ports] + 1 if i >= ports else 0
        storage = writes[i - buffers] + 1 if i >= buffers else 0
        reads.append(max(read_port, storage))
        write_port = writes[i - ports] + 1 if i >= ports else 0
        writes.append(max(reads[-1] + latency, write_port))
    return reads, writes


def check_ports():
    for n, buffers, latency, ports in product(range(1, 17), range(1, 9), range(1, 6), range(1, 6)):
        reads, writes = retime(n, buffers, latency, ports)
        for i, (x, y) in enumerate(zip(reads, writes)):
            closed = max(j * (latency + 1) + (i - j * buffers) // ports
                         for j in range(i // buffers + 1))
            require((x, y) == (closed, closed + latency), ("retiming", i, n, buffers, latency, ports))
        doubled = split_ports(n, 2 * buffers, latency, ports, "RW" * n)
        win = n > 1 and buffers > 1 and (latency > 1 or (ports > 1 and (buffers > 2 or n % 2 == 0)))
        require(doubled == n * latency + 1 and (writes[-1] + 1 < doubled) == win,
                ("retiming versus doubling", n, buffers, latency, ports))
    for n, buffers in product(range(1, 21), range(2, 9)):
        batched = split_ports(n, buffers, 1, 1, batch_order(n, buffers))
        require(batched == 2 * n - 2 * ceil_div(n, buffers) + 1 + (n % buffers == 1),
                ("single port batch", n, buffers))
        require(split_ports(n, buffers, 1, 1, "RW" * n) == n + 1, ("single port first", n, buffers))

    for latency, expected in ((4, (65, 29, 23)), (1, (17, 25, 17))):
        require((split_ports(16, 8, latency, 1, "RW" * 16),
                 split_ports(16, 4, latency, 1, batch_order(16, 4)),
                 retime(16, 4, latency, 1)[1][-1] + 1) == expected, "port comparison")

    for ports, width, groups in product(range(1, 5), range(1, 5), range(1, 5)):
        buffers = ports * width
        n = buffers * groups
        sequence = batch_order(n, buffers)
        beats = [sequence[i:i + ports] for i in range(0, len(sequence), ports)]
        reads = [t for t, beat in enumerate(beats) for op in beat if op == "R"]
        writes = [t for t, beat in enumerate(beats) for op in beat if op == "W"]
        require(all(y > x for x, y in zip(reads, writes)), "shared port dependency")
        require(all(reads[i] > writes[i - buffers] for i in range(buffers, n)), "shared port release")
        require(len(beats) == ceil_div(2 * n, ports), "shared port optimum")
        require(sum(y - x - 1 for x, y in zip(reads, writes)) == n * (buffers // ports - 1),
                "shared port unroll holding")
    print("Ports: retiming 65/29/23, one-read plus one-write reversal 17/25, shared unroll H exact.")


def area(rhythm):
    total = sum(rhythm)
    radii = [Fraction(6) - Fraction(5 * cut, total) for cut in (0, *accumulate(rhythm))]
    return sum(x * x + x * y + y * y for x, y in zip(radii, radii[1:])) / 24


def holding(word, rhythm):
    width = len(set(word))
    open_tiles = {}
    excess = 0
    for beat, size in enumerate(rhythm):
        for lane in word[:size]:
            if lane in open_tiles:
                excess += beat - open_tiles.pop(lane) - 1
            else:
                open_tiles[lane] = beat
        word = word[size:]
    require(not open_tiles and not word and width <= 4, "complete dial transfers")
    return excess


def compositions(total):
    if not total:
        yield ()
    else:
        for first in range(1, min(4, total) + 1):
            for tail in compositions(total - first):
                yield (first,) + tail


def check_area():
    programs = {"A": "AAAAAAAA", "AB": "AABBAABB", "ABCD": "AABBCCDD",
                "story.AB": "ABABABAB", "story.ABCD": "ABCDABCD"}
    points = set()
    by_area = defaultdict(set)
    program_counts = []
    for name, word in programs.items():
        count = 0
        for rhythm in schedules(word, 4):
            count += 1
            a = area(rhythm)
            h = holding(word, rhythm)
            points.add((len(rhythm), len(set(word)), h, a, name))
            by_area[a].add(h)
        program_counts.append(count)
    require(program_counts == [1, 8, 8, 34, 108], "159 complete schedules")
    frontier = {p for p in points if not any(q[:4] != p[:4] and all(x <= y for x, y in zip(q[:4], p[:4]))
                                            for q in points)}
    require(frontier == {(8 // b, b, 0, Fraction(43, 3 * b), name)
                         for b, name in ((1, "A"), (2, "story.AB"), (4, "story.ABCD"))},
            "Pareto frontier")
    require(len(by_area) == 106 and sum(len(h) > 1 for h in by_area.values()) == 34,
            "area is not buffer residency")

    collisions = defaultdict(list)
    fixed_time = []
    for rhythm in compositions(8):
        remaining = [8, *(8 - k for k in accumulate(rhythm))]
        edges = list(zip(remaining, remaining[1:]))
        w1 = sum(Fraction(x + y, 2) for x, y in edges)
        w2 = sum(Fraction(x * x + x * y + y * y, 3) for x, y in edges)
        a = area(rhythm)
        require(8 * a == len(rhythm) + Fraction(5, 4) * w1 + Fraction(25, 64) * w2, "backlog integral")
        collisions[a].append(rhythm)
        if len(rhythm) == 5:
            fixed_time.append((holding(programs["story.ABCD"], rhythm), a))
    require({key: set(ways) for key, ways in collisions.items() if len(ways) > 1} == {
        Fraction(11383, 1536): {(2, 1, 4, 1), (1, 4, 1, 2)},
        Fraction(6905, 768): {(1, 3, 1, 1, 2), (2, 1, 1, 3, 1)},
    }, "eight-transfer area collisions")
    triples = defaultdict(list)
    for triple in combinations(range(-3, 4), 3):
        triples[sum(triple), sum(x * x for x in triple)].append(triple)
    require([terms for terms in triples.values() if len(terms) > 1] == [[(-3, 1, 2), (-2, -1, 3)]],
            "Prouhet-Tarry-Escott triples")
    left, right = (1, 1, 3, 1, 1, 2), (1, 2, 1, 1, 3, 1)
    require(left != right[::-1] and area(left) == area(right) == Fraction(5657, 486), "nine-transfer collision")
    covariance = len(fixed_time) * sum(h * a for h, a in fixed_time)
    covariance -= sum(h for h, _ in fixed_time) * sum(a for _, a in fixed_time)
    require(covariance < 0, "negative area and holding covariance at fixed time")
    print("Area: 159 schedules, 3 Pareto points, 34/106 areas with distinct holding, PTE and 9-transfer collisions.")


def choice_tree(word, final_wait=True, idle_wait=False):
    blocked_ask = blocked_wait = leaves = 0

    def visit(pos, used):
        nonlocal blocked_ask, blocked_wait, leaves
        if pos == len(word) and not final_wait:
            leaves += 1
            return
        ask = pos < len(word) and word[pos] not in used
        wait = bool(used) or idle_wait
        blocked_ask += not ask
        blocked_wait += not wait
        if ask:
            visit(pos + 1, used + word[pos])
        if used:
            if pos < len(word):
                visit(pos, "")
            else:
                leaves += 1

    visit(0, "")
    return blocked_ask, blocked_wait, leaves


def quotient_counts(word):
    # Merge each open state by how many consecutive Asks remain possible at this position.
    states = set()

    def visit(pos, used):
        length = 0
        occupied = set(used)
        for letter in word[pos:]:
            if letter in occupied:
                break
            occupied.add(letter)
            length += 1
        state = (pos, bool(used), length)
        if state in states:
            return
        states.add(state)
        if length:
            visit(pos + 1, used + word[pos])
        if used and pos < len(word):
            visit(pos, "")

    visit(0, "")
    return sum(opened and not more for _, opened, more in states), sum(not opened for _, opened, _ in states)


def flow_shop(a, b, buffers, ordered):
    reads, writes = [], []
    for i, duration in enumerate(a):
        read_port = reads[i - 1] + a[i - 1] if i else 0
        write_port = writes[i - 1] + b[i - 1] if i else 0
        release = writes[i - buffers] + b[i - buffers] if i >= buffers else 0
        order = writes[i - 1] if ordered and i else 0
        reads.append(max(read_port, release, order))
        writes.append(max(reads[-1] + duration, write_port))
    return reads, writes


def check_bubbles_and_marionettes():
    words = ("AAAAAAAA", "AABBAABB", "AABBCCDD", "ABABABAB", "ABCDABCD")
    totals = [choice_tree(word) for word in words]
    require(tuple(map(sum, zip(*totals))) == (224, 224, 159), "dial tree")
    for letters in product("ABC", repeat=6):
        asks, waits, _ = choice_tree("".join(letters))
        require(asks == waits, ("tree without bubbles", letters))
    for latency in range(1, 9):
        # Empty ticks before the write is ready expose compulsory Wait edges.
        action_sets = [{"Ask"}, {"Wait"}] + [{"Wait"} for _ in range(1, latency)] + [{"Ask"}, {"Wait"}]
        ask = sum("Ask" not in actions for actions in action_sets)
        wait = sum("Wait" not in actions for actions in action_sets)
        require(ask - wait == latency - 1 and (latency != 3 or (ask, wait) == (4, 2)), "forced bubbles")
    ask, wait, leaves = choice_tree(words[-1], final_wait=False)
    require(wait - ask == leaves == 108, "omitted final Wait")
    require(quotient_counts(words[-1]) == (5, 8), "merged choice states")
    require(choice_tree(words[-1], idle_wait=True)[:2] == (116, 0), "discretionary idle Wait")

    rng = Random(20261226)
    for sample in range(200):
        a = [rng.randint(1, 5) for _ in range(8)]
        b = [rng.randint(1, 5) for _ in range(8)]
        free = flow_shop(a, b, 2, False)
        for buffers in range(2, 9):
            require(flow_shop(a, b, buffers, True) == free, ("blocking collapse", sample, buffers))
        r, w = free
        require(all(w[i - 2] + b[i - 2] <= w[i - 1] for i in range(2, 8)), "write edge dominance")
        for i in range(1, 8):
            require(r[i] >= w[i - 1], "two-buffer issue order")
    print("Bubbles: 224 = 224, single tile 4 - 2 = 2, three sharpness witnesses.")
    print("Marionettes: 200/200 profiles, ordered B=2..8 matches free B=2.")


def check_clocks():
    for stride, latency, buffers in product(range(1, 9), range(1, 17), range(1, 9)):
        issued = []
        for frame in range(32):
            released = issued[frame - buffers] + latency + 1 if frame >= buffers else 0
            issued.append(max(frame * stride, released))
        require((issued == [i * stride for i in range(32)]) == (buffers * stride >= latency + 1),
                ("release threshold", stride, latency, buffers))
    require([ceil_div(latency + 1, 4) for latency in (4, 8, 12)] == [2, 3, 4], "stride four")

    def spread(word, p, q):
        errors = list(accumulate((q * bit - p for bit in word), initial=0))
        return max(errors) - min(errors)

    for p, q in ((1, 2), (3, 7), (3, 8), (8, 13), (7, 16)):
        frames = Counter()
        for hits in combinations(range(q), p):
            active = set(hits)
            frames[spread([int(i in active) for i in range(q)], p, q)] += 1
        mechanical = [((i + 1) * p) // q - (i * p) // q for i in range(q)]
        require(min(frames) == spread(mechanical, p, q) == q - 1 and frames[q - 1] == q,
                ("balanced word minimax", p, q))
        if (p, q) == (8, 13):
            require(sum(frames.values()) == 1287 and spread([1] * 8 + [0] * 5, p, q) == 40,
                    "eight-to-five carry")
            observed = [int(c == "T") for c in "TWTWTTWTTWTWT"]
            require(sum(observed) == p and spread(observed, p, q) == 12, "Image 10 colour word")
    print("Clocks: BR >= L+1, 8:5 minimax 12/13, exactly 13 of 1,287 frames.")


# The 20 channel masks per row from the published EIM-1 raster, in row order.
RASTER_HEX = """
04008000800080c280802b000080804080000000
0000004820000450100c38140002021418030001
0000000000000081010080100000100000050000
0000000000000024240020000000000000820008
80080090800000012150d7000080010042188044
0000100400080081200049010001c00000a80000
0020020000000000000000001000000000000000
0000000000000092400001000040080000000020
00004000000001d00c1061000000080000000000
0000000800000000008004000001010000000400
0000000000000003480013000000000000040800
000000000000000c20014800000a202000010080
000000000000006c000020000000800000000500
00001000000000480000a0000000200000000000
00000010000800d200089000000a204880200000
0000800000000080000002000022020000000000
0000800000000082000001000000200000001040
0000000000000000000010000040000000000000
0000000000000000000000000018000000000000
0000000000000000000000000000000000000000
0000400000000000104040000000040000400000
0000000000020002000020000000400000200008
0000000000000002040002008002132000000800
0000020000804260000044000020020c10800000
0000000000000183220044000091620819090040
0000000000000000000000000001000000000000
0000800000000080000020008000000040000000
00020000000000e1000041000050000020000000
001000000000000512021000101101111c001004
0000000000000000000000000000000000000000
0000000000000000000000000000000000000000
0000000000000000000000000000000000000000
0000000000000000000000000000000000000000
0000000000000000000000000000000000000000
0000000000000000000000000000000000000000
0000000000000000000000000000000000000000
0000000000000000000000000000000000000000
0000000000000000000000000000000000000000
0000000000000000000000000000000000000000
0000000000000000000000000000000000000000
0000000000000000000000000000000000000000
0000000000000000000000000000000000000000
0000000000000000000000000000000000000000
0000000000000000000000000000000000000000
0000000000000000000000000000000000000000
0000000000000000000000000000000000000000
0000000000000000000000000000000000000000
0000000000000000000000000000000000000000
0000000000000000000000000000000000000000
0000000000000000000000000000000000000000
0000000000000000000000000000000000000000
0000000000000000000000000000000000000000
0000000000000000000000000000000000000000
0000000000000000000000000000000000000000
0000000000000000000000000000000000000000
0040200400042020044020002004200004800424
0000d200000000801004200020ff040048000014
00020810000400718608200000df224000104009
0000000000000066008000000093000000004200
0000201800000242000040000090004c00200000
0000000000000001000000000081080008000306
0000000200000008800042006280000020000100
0001020000000000000004000000020019025800
004082000000201010c000000404800000000004
0002000000000400000800001d88390a41000d00
0000490900000400402084000252a200be000000
0008020000120820040144000000807080142014
00008010000000c800100000020902020b000210
0000002200208022020a01000080806240000204
0000002100808052000000008202000021000000
00001400002093b50820200000fd202818648000
00002000004002b7000202000092480001004840
00000004004000280220010000330f0041000000
000000400000005000a614000000020000000000
000000000000014100094000020e800012000000
0000002000000000001400000080100010000000
0000000000000000000000000001200100000000
000000100004000000780800000031b4e202a0c0
0020200100000000006000000080400041000000
0000000000000080008040000000000000000000
00000000000000010000000005100b1108008000
0000000000000008040008000208041060000000
00000100004300000000000000e012000010c100
00500000004000402000010000604a0000002400
0000000000000000000001008000410000001000
0000000000000000000000000100000401000000
0000000000000000000000000000000000000400
0000002000000000000000000000000000000000
0000000000400000100000000000000000000100
0004000000000000000000001000000000000000
0000800000008000000040000000000000000000
0008010100a206100400000002e5080401004000
000400000004e4004004000000a1000000000002
00090000006c710800800000000f000008000000
0000000000820000000000000004400001000080
0000000000000010000000000001800000000000
0000000000000000100018000020000000200000
0000000000020008000084000000020000000000
000000000000000000000400004000000c000020
0000800800400000000080000008000000044000
0020000000600000000040000010010000000800
0000000000200000401012000c02102200b40000
000500000000010430000a000400412282210540
0040000000000000005010000008000001000000
0000000000000080100000008100400880002000
000000000000000080000000200000000000e001
00104000000000000a0000000088000000000000
0000000000000041002000000004000000000000
0000000000000002600000000000000000000400
0000000000000008400001000000000000004000
0001400000000030001400008010014014000000
0020000000000100801008000000200000000000
00000000000020000000000000014000000a0000
0000000000200400000000000200000000410080
0000000000000000000000000200000000000000
0000140000000001000000000060000000000000
0000080000020000080021000040020003101000
00080000008a010002000000004a800004102049
0010080200000004400104000028002008000040
0000000000000000080400000114000000800100
0000000000000000000040000044020010002100
0020000000004000000000000040000000000000
0000004000000000000080000040010010000201
00100c0000000000004020000010080810000000
0000000000004400000001000004010400080800
0008200000040000000006000006008800000008
0080000000000000208080000040002000080100
0080200100000000008001000008801000200202
0000000000000000000800001014001102000800
"""


def rotation_distribution(cells):
    """Count within-row rotations by the number of coincident channel pairs."""
    multi = [cell for cell in cells if sum(cell) > 1]
    singles = sum(sum(cell) == 1 for cell in cells)
    # Each packed byte is a slot load of at most 20, so adding cannot carry.
    packed = Counter({0: 1})
    for index, cell in enumerate(multi):
        offsets = range(8) if index else range(1)
        rotations = Counter(int.from_bytes(bytes(cell[k:] + cell[:k]), "little") for k in offsets)
        next_packed = Counter()
        for shift, multiplicity in rotations.items():
            for load, count in packed.items():
                next_packed[load + shift] += count * multiplicity
        packed = next_packed

    # Rotating the whole row preserves its pair count. Singleton slots are exchangeable.
    sorted_loads = Counter()
    for load, count in packed.items():
        sorted_loads[tuple(sorted(load.to_bytes(8, "little")))] += count * (8 if multi else 1)
    for _ in range(singles):
        next_loads = Counter()
        for load, count in sorted_loads.items():
            for j in range(8):
                next_loads[tuple(sorted(load[:j] + (load[j] + 1,) + load[j + 1:]))] += count
        sorted_loads = next_loads
    distribution = Counter()
    for load, count in sorted_loads.items():
        distribution[sum(comb(x, 2) for x in load)] += count
    require(sum(distribution.values()) == 8 ** (singles + len(multi)), "row rotation mass")
    return distribution


def rotation_tail(distributions, observed, skip):
    total = [1]
    threshold = 0
    for line, distribution in enumerate(distributions):
        if line in skip:
            continue
        threshold += observed[line]
        next_total = [0] * (len(total) + max(distribution))
        for shift, count in sorted(distribution.items()):
            for j, ways in enumerate(total):
                next_total[j + shift] += count * ways
        total = next_total
    return threshold, Fraction(sum(total[threshold:]), sum(total)), sum(total)


def golden_floor(i):
    """Return floor(i * (3 - sqrt(5)) / 2) using integer square roots."""
    rad = isqrt(5 * i * i)
    return (3 * i - rad - 1) // 2 if i > 0 else (3 * i + rad) // 2


def bank_score(banks):
    counts = Counter(banks).values()
    return max(counts), sum(comb(n, 2) for n in counts)


def check_visual_nulls():
    # Rounded peak-minus-background scores from the five bands in Image 08.
    fetch = ((142, 92, 1, -1, 1), (16, 126, 90, 0, 0),
             (4, 13, 126, 102, 54), (14, 8, 18, 130, 119))
    write = ((17, 134, 15, 0, 0), (0, 16, 132, 16, 0),
             (0, 4, 16, 129, 17), (15, 14, 9, 22, 144))
    reads = [row.index(max(row)) for row in fetch]
    writes = [row.index(max(row)) for row in write]
    require(reads == list(range(4)) and writes == list(range(1, 5)), "Image 08 timing")
    require(all([i for i, value in enumerate(row) if value > 100] == [band]
                for band, row in zip(writes, write)), "Image 08 unit write bands")
    require(all([i for i, value in enumerate(row) if value > 85] == [band, band + 1]
                for band, row in zip(reads, fetch)), "Image 08 two-band dwell")
    require(sum(y - x - 1 for x, y in zip(reads, writes)) == 0, "Image 08 holding")

    # Bank counts change only when a phase makes one point cross a bank boundary.
    banks = 32
    unit_stride = bank_score(range(banks))
    golden = set()
    for phase_point in range(banks):
        indices = [i - phase_point for i in range(banks)]
        golden.add(bank_score([golden_floor(banks * i) % banks for i in indices]))
    require(unit_stride == (1, 0) and golden == {(2, 2), (2, 3), (2, 4), (2, 5)},
            "Image 10 fixed-bank comparison")

    rows = [bytes.fromhex(row) for row in RASTER_HEX.split()]
    bit_order = (0, 3, 1, 4, 2, 5, 6, 7)
    require(len(rows) == 129 and all(len(row) == 20 for row in rows), "Braille raster dimensions")
    cells = [[tuple((mask >> bit) & 1 for bit in bit_order) for mask in row if mask] for row in rows]
    distributions = [rotation_distribution(row) for row in cells]
    loads = [sum(slot) for row in cells for slot in (zip(*row) if row else [(0,)] * 8)]
    observed = [sum(comb(x, 2) for x in loads[i:i + 8]) for i in range(0, len(loads), 8)]
    pairs, full, mass = rotation_tail(distributions, observed, ())
    trimmed_pairs, trimmed, trimmed_mass = rotation_tail(distributions, observed, (0, 55))
    require(sum(loads) == 1038 and (pairs, trimmed_pairs) == (875, 794)
            and mass == 8 ** 696 and trimmed_mass == 8 ** sum(len(row) for i, row in enumerate(cells) if i not in (0, 55)),
            "rotation sample and pair counts")
    require(round(full * 10**10) == 3232947 and round(trimmed * 10**10) == 713825765,
            "exact rotation tails")

    slots = [tuple((mask >> bit) & 1 for mask in row) for row in rows for bit in bit_order]
    lag = 2
    score = sum(x * y - sum(a * b for a, b in zip(left, right))
                for x, y, left, right in zip(loads, loads[lag:], slots, slots[lag:]))
    # The original seeded rotation experiment counted 111 exceedances in 9,999 draws.
    raw = Fraction(111 + 1, 9999 + 1)
    require(score == 1605 and lag * 16 == 32 and raw == Fraction(7, 625)
            and Fraction(1, 120) < raw < Fraction(1, 20), "32-second corrected lag")
    print("Visual nulls: Image 08 one-beat writes, Image 10 fixed-bank loss, Braille rotation p=0.0714 without rows 0 and 55.")
    print("Lag: 32 seconds, reference p=0.0112 exceeds the six-test cutoff 1/120.")


def main():
    check_buffers()
    check_ports()
    check_area()
    check_bubbles_and_marionettes()
    check_clocks()
    check_visual_nulls()
    print("PASS: all five theorem families and visual nulls")


if __name__ == "__main__":
    main()
