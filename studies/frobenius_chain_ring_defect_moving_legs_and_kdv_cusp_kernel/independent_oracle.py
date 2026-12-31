"""Recompute the certificate by row sweeps, interval products and monomial actions."""
import argparse
from collections import Counter
from itertools import groupby, product
import json
from math import gcd
import os
import stat
import sys


class MathematicalFailure(Exception):
    pass


def reject_float(token):
    raise ValueError(token)


def encode(data):
    return json.dumps(data, ensure_ascii=True, separators=(",", ":"), sort_keys=True).encode() + b"\n"


def locate(path, wants_directory=False):
    full = path if os.path.isabs(path) else os.getcwd() + "/" + path
    walked = "/"
    for piece in full.split("/"):
        if not piece:
            continue
        walked = os.path.join(walked, piece)
        information = os.lstat(walked)
        if stat.S_ISLNK(information.st_mode):
            raise OSError("symbolic path")
    regular = stat.S_ISDIR if wants_directory else stat.S_ISREG
    if not regular(os.lstat(walked).st_mode):
        raise OSError("wrong path type")
    return os.path.abspath(walked)


class Packed:
    """Packed base-b digits, with long division in the monic defining polynomial."""

    def __init__(self, base, polynomial, pi, generator):
        self.base = base
        self.degree = len(polynomial) - 1
        self.size = 1
        for _ in range(self.degree):
            self.size *= base
        self.pi = pi
        self.poly = polynomial
        self.digits = [self.unpack(i) for i in range(self.size)]
        self.plus = [[self.pack(x + y for x, y in zip(a, b)) for b in self.digits]
                     for a in self.digits]
        self.times = [[self.mult(a, b) for b in self.digits] for a in self.digits]
        self.conjugate = []
        for digits in self.digits:
            y = 0
            for digit in reversed(digits):
                y = self.plus[self.times[generator][y]][digit]
            self.conjugate.append(y)

    def unpack(self, n):
        digits = []
        for _ in range(self.degree):
            n, digit = divmod(n, self.base)
            digits.append(digit)
        return digits

    def pack(self, digits):
        n, place = 0, 1
        for c in digits:
            n += (c % self.base) * place
            place *= self.base
        return n

    def mult(self, a, b):
        current = [0] * (2 * self.degree - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                current[i + j] += x * y
        while len(current) > self.degree:
            coefficient = current.pop()
            for index, divisor in enumerate(self.poly[:-1], start=len(current) - self.degree):
                current[index] -= coefficient * divisor
        return self.pack(current)

    def dot(self, row, vector):
        total = 0
        for a, b in zip(row, vector):
            total = self.plus[total][self.times[a][b]]
        return total


def cardinal_length(size, residue):
    answer = 0
    while size > 1:
        size, remainder = divmod(size, residue)
        if remainder:
            raise MathematicalFailure
        answer += 1
    return answer


def row_parts(increments):
    return tuple(i for i in increments if i)


def chain_census(verify):
    domains = {
        "F4^0": (2, (1, 1, 1), 0, 3, 0),
        "F4^2": (2, (1, 1, 1), 0, 3, 2),
        "F4^3": (2, (1, 1, 1), 0, 3, 3),
        "GR(4,2)^2": (4, (1, 1, 1), 2, 15, 2),
        "F8^2": (2, (1, 1, 0, 1), 0, 4, 2),
        "(F2[t]/t^3)^2": (2, (0, 0, 0, 1), 2, 6, 2),
        "(Z/8)^2": (8, (0, 1), 2, 0, 2),
    }
    censuses = {}
    for name, (base, polynomial, pi, generator, rank) in domains.items():
        ring = Packed(base, polynomial, pi, generator)
        scalars = tuple(range(ring.size))
        # The ideal size follows from the row of the multiplication table.
        residue = ring.size // len(set(ring.times[pi]))
        k = cardinal_length(ring.size, residue)
        a = tuple(ring.conjugate)
        verify(sorted(a) == list(scalars))
        order = 1
        composition = a
        while composition != scalars:
            composition = tuple(a[c] for c in composition)
            order += 1

        vectors = list(product(scalars, repeat=rank))
        coordinate = {v: i for i, v in enumerate(vectors)}
        permuted = [1 << coordinate[tuple(a[x] for x in v)] for v in vectors]
        bits = [1 << i for i in range(len(vectors))]
        kernels = set()
        for row in vectors:
            zero_set = sum(bit for bit, v in zip(bits, vectors) if ring.dot(row, v) == 0)
            kernels.add(zero_set)
        ambient = (1 << len(vectors)) - 1
        levels = [{ambient}]
        for _ in range(rank + 1):
            levels.append({whole & kernel for whole in levels[-1] for kernel in kernels})
        verify(levels[-1] == levels[-2])

        def twist(mask):
            return sum(image for image, bit in zip(permuted, bits) if mask & bit)

        submodules = levels[-1]
        translated = {mask: twist(mask) for mask in submodules}
        verify(set(translated.values()) == submodules)
        hist = Counter()
        total_optima = [0] * len(levels)
        fixed = 0
        for submodule in submodules:
            fixed += translated[submodule] == submodule
            optima = []
            for probes in levels:
                best, killing_best = 0, 0
                for kernel in probes:
                    untwisted = (submodule & kernel).bit_count()
                    twisted = (submodule & translated[kernel]).bit_count()
                    gap = cardinal_length(untwisted, residue) - cardinal_length(twisted, residue)
                    best = max(best, gap)
                    if submodule & kernel == submodule:
                        killing_best = max(killing_best, gap)
                verify(best == killing_best)
                optima.append(best)
            increments = [b - a for a, b in zip(optima, optima[1:])]
            parts = row_parts(increments)
            verify(0 not in parts and all(0 <= i <= k for i in increments))
            verify(optima[-1] == cardinal_length(
                submodule.bit_count(), residue
            ) - cardinal_length((submodule & translated[submodule]).bit_count(), residue))
            hist[parts] += 1
            total_optima = [x + y for x, y in zip(total_optima, optima)]
        censuses[name] = {"residue_size": residue, "chain_length": k, "automorphism_order": order,
                          "submodules": len(submodules), "fixed": fixed,
                          "parts_histogram": [[list(x), hist[x]] for x in sorted(hist)],
                          "signed_optimum_totals": total_optima}

    ring = Packed(4, (1, 1, 1), 2, 15)
    w = ring.base
    slopes = (w, ring.times[ring.pi][w])
    scalars = range(ring.size)
    graph_generators = [(1, 0, slopes[0], 0), (0, 1, 0, slopes[1])]
    multiples = [set(ring.times[c]) for c in scalars]
    one_row = 0
    for row in product(scalars, repeat=4):
        conjugated = tuple(ring.conjugate[x] for x in row)

        def size(probe):
            left, right = (ring.dot(probe, v) for v in graph_generators)
            # The two principal ideals are nested, so their sum is their union.
            return len(multiples[left] | multiples[right])

        gap = cardinal_length(size(conjugated), 4) - cardinal_length(size(row), 4)
        one_row = max(one_row, gap)
        verify(size(row) >= 1 and size(conjugated) >= 1)

    # Enumerate S, T = sigma^-1 S and H = S ∩ T as explicit sets.
    conjugate = ring.conjugate
    siginv = [0] * ring.size
    for i, c in enumerate(conjugate):
        siginv[c] = i
    graph = [tuple(ring.plus[a][b] for a, b in zip(
        (ring.times[x][a] for a in graph_generators[0]),
        (ring.times[y][b] for b in graph_generators[1])
    )) for x, y in product(scalars, repeat=2)]
    twisted = {tuple(siginv[a] for a in v) for v in graph}
    common = set(graph) & twisted
    submodule_length = cardinal_length(len(graph), 4)
    intersection_length = cardinal_length(len(common), 4)
    quotient_length = cardinal_length(len(twisted), 4) - intersection_length
    two_rows = quotient_length
    parts = row_parts((one_row, two_rows - one_row))
    verify(sum(parts) == quotient_length)

    # Cross-check the parts against the layer dimensions of the enumerated quotient.
    def layer_parts(num, den):
        sizes = []
        for power in (1, ring.pi, ring.times[ring.pi][ring.pi]):
            keys = set()
            for v in num:
                scaled = tuple(ring.times[power][a] for a in v)
                keys.add(frozenset(tuple(ring.plus[a][b] for a, b in zip(scaled, d))
                                   for d in den))
            sizes.append(len(keys))
        verify(sizes[-1] == 1)
        dims = [cardinal_length(sizes[j - 1] // sizes[j], 4) for j in (1, 2)]
        return row_parts(sum(d >= i for d in dims) for i in range(1, max(dims) + 1))

    verify(parts == layer_parts(twisted, common))

    killed_rows = [(next(i for i in scalars if ring.plus[i][slopes[0]] == 0), 0, 1, 0),
                   (0, next(i for i in scalars if ring.plus[i][slopes[1]] == 0), 0, 1)]
    verify(all(ring.dot(row, v) == 0 for row in killed_rows for v in graph))
    killed_image = {tuple(ring.dot(row, v) for row in killed_rows) for v in graph}
    verify(len(killed_image) == 1)
    conjugated_rows = [tuple(conjugate[a] for a in row) for row in killed_rows]
    image = {tuple(ring.dot(row, v) for row in conjugated_rows) for v in graph}
    verify(cardinal_length(len(image), 4) == two_rows)
    hidden = {v[1] for v in image}
    verify(hidden <= multiples[ring.pi] and len(hidden) > 1)
    return {"censuses": censuses, "graph": {"one_row_optimum": one_row, "two_row_optimum": two_rows,
            "parts": list(parts), "hidden_layer_length": cardinal_length(len(hidden), 4),
            "submodule_length": submodule_length, "intersection_length": intersection_length,
            "quotient_length": quotient_length},
            "length_three_graphs": full_graph_sweep(verify),
            "order_three_module": order_three_oracle(verify)}


def order_three_oracle(verify):
    """Recompute the order-three GR(4,3) module by direct generator enumeration.

    Distinct from the primary: packed digit arithmetic, modules enumerated from
    their own generators, ideal lengths from principal-ideal unions, and parts
    recovered from increments of the signed optima.
    """
    ring = Packed(4, (3, 1, 2, 1), 2, 16)
    scalars = tuple(range(ring.size))
    conjugate = ring.conjugate
    verify(sorted(conjugate) == list(scalars))
    order = 1
    composition = tuple(conjugate)
    while composition != scalars:
        composition = tuple(conjugate[c] for c in composition)
        order += 1
    residue = ring.size // len(set(ring.times[ring.pi]))
    k = cardinal_length(ring.size, residue)
    w = ring.base
    w2 = ring.times[w][w]
    two = ring.pi
    u = (1, w, w2)
    su = tuple(conjugate[a] for a in u)
    s2u = tuple(conjugate[a] for a in su)

    def scale(c, v):
        return tuple(ring.times[c][a] for a in v)

    def add(v, wv):
        return tuple(ring.plus[a][b] for a, b in zip(v, wv))

    def enumerate_from(gens):
        seen = set()
        for a in scalars:
            for b in scalars:
                seen.add(add(scale(a, gens[0]), scale(b, gens[1])))
        return seen

    S = enumerate_from([u, scale(two, su)])
    T = enumerate_from([s2u, scale(two, u)])
    Tw = enumerate_from([su, scale(two, s2u)])
    H = S & T
    Hw = S & Tw
    submodule_length = cardinal_length(len(S), residue)
    intersection_length = cardinal_length(len(H), residue)
    verify(submodule_length == cardinal_length(len(T), residue) == cardinal_length(len(Tw), residue))
    verify(intersection_length == cardinal_length(len(Hw), residue))
    fwd_quotient = cardinal_length(len(T), residue) - intersection_length
    bwd_quotient = cardinal_length(len(Tw), residue) - cardinal_length(len(Hw), residue)

    # Ideal lengths from principal-ideal unions (nested in a chain ring).
    multiples = [set(ring.times[c]) for c in scalars]
    ell_table = [[cardinal_length(len(multiples[x] | multiples[y]), residue)
                 for y in scalars] for x in scalars]

    # Full one-row sweep over all 64^3 rows.
    fwd_max = bwd_max = 0
    perp = []
    for row in product(scalars, repeat=3):
        bu = ring.dot(row, u)
        bsu = ring.dot(row, su)
        bs2u = ring.dot(row, s2u)
        base = ell_table[bu][ring.times[two][bsu]]
        fwd_max = max(fwd_max, ell_table[bs2u][ring.times[two][bu]] - base)
        bwd_max = max(bwd_max, ell_table[bsu][ring.times[two][bs2u]] - base)
        if bu == 0 and ring.times[two][bsu] == 0:
            perp.append((row, bsu, ring.times[two][bs2u], ell_table[bs2u][0]))

    fwd_optima = [0, fwd_max, fwd_quotient]
    bwd_optima = [0, bwd_max, bwd_quotient]
    fwd_parts = row_parts(b - a for a, b in zip(fwd_optima, fwd_optima[1:]))
    bwd_parts = row_parts(b - a for a, b in zip(bwd_optima, bwd_optima[1:]))
    fwd_totals = [sum(fwd_parts[:r]) for r in range(k + 1)]
    bwd_totals = [sum(bwd_parts[:r]) for r in range(k + 1)]
    verify(fwd_totals == fwd_optima and bwd_totals == bwd_optima)
    verify(sum(fwd_parts) == fwd_quotient and sum(bwd_parts) == bwd_quotient)
    verify(fwd_parts != bwd_parts)

    # Cross-check the parts against the layer dimensions of the enumerated quotients.
    def layer_parts(num, den):
        sizes = []
        for power in (1, ring.pi, ring.times[ring.pi][ring.pi]):
            keys = set()
            for v in num:
                scaled = scale(power, v)
                keys.add(frozenset(add(scaled, d) for d in den))
            sizes.append(len(keys))
        verify(sizes[-1] == 1)
        dims = [cardinal_length(sizes[j - 1] // sizes[j], residue) for j in (1, 2)]
        return row_parts(sum(d >= i for d in dims) for i in range(1, max(dims) + 1))

    verify(fwd_parts == layer_parts(T, H) and bwd_parts == layer_parts(Tw, Hw))

    # Attainment, verified by direct image enumeration.
    fwd_witness = next((row for row, _, _, lbt in perp if lbt == fwd_totals[2]), None)
    verify(fwd_witness is not None)
    pair = [fwd_witness, (0, 0, 0)]
    killed = {tuple(ring.dot(row, v) for row in pair) for v in S}
    image = {tuple(ring.dot(row, v) for row in pair) for v in T}
    verify(len(killed) == 1 and cardinal_length(len(image), residue) == fwd_totals[2])

    def pair_ell(v1, v2):
        left = {scale(a, v1) for a in scalars}
        right = {scale(a, v2) for a in scalars}
        return cardinal_length(len(left) * len(right) // len(left & right), residue)

    classes = {}
    for row, bsu, bs2u2, _ in perp:
        classes.setdefault((bsu, bs2u2), row)
    bwd_witness = None
    for key1 in sorted(classes):
        for key2 in sorted(classes):
            if pair_ell((key1[0], key2[0]), (key1[1], key2[1])) == bwd_totals[2]:
                bwd_witness = (classes[key1], classes[key2])
                break
        if bwd_witness is not None:
            break
    verify(bwd_witness is not None)
    pair = list(bwd_witness)
    killed = {tuple(ring.dot(row, v) for row in pair) for v in S}
    image = {tuple(ring.dot(row, v) for row in pair) for v in Tw}
    verify(len(killed) == 1 and cardinal_length(len(image), residue) == bwd_totals[2])

    return {"chain_length": k, "residue_size": residue, "automorphism_order": order,
            "submodule_length": submodule_length, "intersection_length": intersection_length,
            "forward": {"parts": list(fwd_parts), "optimum_totals": fwd_totals,
                        "row_sweep_maximum": fwd_max, "quotient_length": fwd_quotient},
            "backward": {"parts": list(bwd_parts), "optimum_totals": bwd_totals,
                         "row_sweep_maximum": bwd_max, "quotient_length": bwd_quotient}}


def full_graph_sweep(verify):
    ring = Packed(8, (1, 1, 1), 2, 63)
    scalars = range(ring.size)
    ideal_sizes = [len(set(row)) for row in ring.times]
    slope = ring.base
    result = []
    for i in range(cardinal_length(ring.size, 4)):
        optimum = killing_optimum = 0
        for row in product(scalars, repeat=2):
            a = ring.dot(row, (1, slope))
            twisted = tuple(ring.conjugate[x] for x in row)
            b = ring.dot(twisted, (1, slope))
            gap = cardinal_length(ideal_sizes[b], 4) - cardinal_length(ideal_sizes[a], 4)
            optimum = max(optimum, gap)
            if a == 0:
                killing_optimum = max(killing_optimum, gap)
        verify(optimum == killing_optimum)
        result.append([i, optimum])
        slope = ring.times[slope][ring.pi]
    return result


def multiply(a, b):
    a0, a1, a2, a3 = a
    b0, b1, b2, b3 = b
    return (a0 * b0 + a1 * b2, a0 * b1 + a1 * b3, a2 * b0 + a3 * b2, a2 * b1 + a3 * b3)


def valuation(n):
    if n == 0:
        raise MathematicalFailure
    order = 0
    while n % 2 == 0:
        order += 1
        n //= 2
    return order


def matrix_walk(arrows, start, stop):
    numerator = (1, 0, 0, 1)
    for k in range(stop - 1, start - 1, -1):
        numerator = multiply(numerator, arrows[k])
    a, b, c, d = numerator
    denominator_order = 3 * (stop - start)
    entry_order = min(valuation(x) for x in numerator if x)
    inverse_order = valuation(a * d - b * c) - denominator_order
    return max(0, denominator_order - entry_order, inverse_order - entry_order)


def bounded_walks(verify):
    # Every displayed matrix is the numerator over 8, including the identity.
    numerators = ((8, 0, 0, 8), (64, 0, 0, 1), (8, 4, 0, 8), (8, 0, 8, 8), (0, 8, -8, 0),
                  (16, 0, 0, 8))
    verify(multiply(numerators[2], numerators[3]) != multiply(numerators[3], numerators[2]))
    failures = [Counter() for _ in range(4)]
    least = Counter()
    cases = intervals = 0
    for seq in product(numerators, repeat=4):
        walk = {(j - i, i, j): matrix_walk(seq, i, j) for j in range(1, 5) for i in range(j)}
        for inside in product((0, 1, 3), repeat=3):
            weights = (0,) + inside + (0,)
            longest = max((sum(1 for _ in block) for on, block in groupby(map(bool, weights))
                           if on), default=0)
            cutoff = 1 + longest
            regular = []
            heights = [[], [], []]
            required = 0
            for (length, i, j), distance in walk.items():
                weight = weights[i] + weights[j]
                if not weight and distance:
                    regular.append(length)
                if weight:
                    quotient, remainder = divmod(distance, weight)
                    required = max(required, quotient + bool(remainder))
                for h, failures_at_height in enumerate(heights):
                    if distance > h * weight:
                        failures_at_height.append(length)
                intervals += 1
            for histogram, bad in zip(failures, (regular, *heights)):
                first = min(bad, default=0)
                verify(first <= cutoff)
                histogram[first] += 1
            verify(min(heights[0], default=0) <= 1)
            if not regular:
                least[required] += 1
            cases += 1

    sharp = []
    identity = (8, 0, 0, 8)
    scaling = (16, 0, 0, 8)
    for length in range(25):
        row = [length]
        # Linear witness: marks 0, 1..length, 0; the first arrow scales by 2.
        marks = [0] + [1] * length + [0]
        arrows = [scaling] + [identity] * length
        bad = [[], []]
        for start in range(length + 1):
            for stop in range(start + 1, length + 2):
                distance = matrix_walk(arrows, start, stop)
                weight = marks[start] + marks[stop]
                if distance and not weight:
                    bad[0].append(stop - start)
                if distance > weight:
                    bad[1].append(stop - start)
        row.extend(min(which, default=0) for which in bad)
        # Periodic witness on the cycle of period length + 2, through real matrices.
        period = length + 2
        marked = {(period - 1 + j) % period for j in range(length)}
        arrows = [identity] * period
        arrows[period - 2] = scaling
        doubled = arrows * 2
        bad = [[], []]
        for start in range(period):
            for stop in range(start + 1, start + period + 1):
                distance = matrix_walk(doubled, start, stop)
                weight = int(start % period in marked) + int(stop % period in marked)
                if distance and not weight:
                    bad[0].append(stop - start)
                if distance > weight:
                    bad[1].append(stop - start)
        row.extend(min(which, default=0) for which in bad)
        verify(all(value == length + 1 for value in row[1:]))
        sharp.append(row)
    return {"cases": cases, "intervals": intervals, "least_heights": sorted(least.items()),
            "first_failures": [sorted(h.items()) for h in failures], "sharpness": sharp}


def darbouxs(m, n):
    """Apply B, take ordinary derivatives of the resulting monomial, then apply A."""
    if m == 0:
        return 1
    coefficient = n + 1
    exponent = n - 1
    for _ in range(m - 2):
        coefficient *= exponent
        exponent -= 1
    return coefficient * (exponent - 1)


def action_column(order, action):
    # Newton coefficients in the monic falling factorial basis.
    values = [action(n) for n in range(order + 1)]
    terms = []
    denominator = 1
    for j in range(order + 1):
        quotient, remainder = divmod(values[0], denominator)
        if remainder:
            raise MathematicalFailure
        if quotient:
            terms.append([j - order, j, quotient])
        values = [y - x for x, y in zip(values, values[1:])]
        denominator *= j + 1
    return terms


def spectral_oracle(verify):
    def l(n):
        return darbouxs(2, n)

    def p(n):
        return darbouxs(3, n)

    def square(n):
        return p(n) * p(n - 3)

    for n in range(-3, 7):
        verify(square(n) == l(n) * l(n - 2) * l(n - 4))
        verify(p(n) * l(n - 3) == l(n) * p(n - 2))
    operators = {"L": action_column(2, l), "P": action_column(3, p),
                 "P2": action_column(6, square)}
    modulus_list = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 16, 18, 25, 27, 30, 32, 45, 60, 72, 105]
    divisors = {0: 1}
    factorial_so_far = 1
    kernels = []
    for m in range(2, 39):
        values = [darbouxs(m, n) for n in range(-7, m + 9)]
        fixed_divisor = gcd(*values)
        verify(fixed_divisor == m * factorial_so_far)
        factorial_so_far *= m - 1
        window = [darbouxs(m, n) for n in range(-1, m)]
        verify(abs(window[1]) == fixed_divisor and abs(window[-1]) == fixed_divisor)
        verify(all(v == 0 for n, v in enumerate(window, -1) if n not in (0, m - 1)))
        divisors[m] = fixed_divisor
        kernels.append([m, fixed_divisor, [n // gcd(n, fixed_divisor) for n in modulus_list]])
    spectra = []
    for n in (2, 3, 4, 6):
        tuples = killed = 1
        for m in (0, 2, 3, 4, 5, 6):
            tuples *= n
            killed *= gcd(n, divisors[m])
        spectra.append([n, tuples, killed])
    survivors = []
    losses = []
    for prime in (2, 3, 5, 7, 11):
        live = [m for m in divisors if divisors[m] % prime]
        survivors.append([prime, live])
        modulus = prime
        for _ in range(3):
            remaining = modulus
            first = 1
            while remaining != 1:
                first += 1
                remaining //= gcd(first, remaining)
            verify(divisors[first] % modulus == 0)
            losses.append([modulus, first])
            modulus *= prime
    return {"operators": operators, "moduli": modulus_list, "kernels": kernels,
            "small_tuple_spectra": spectra, "survivors": survivors, "first_monic_losses": losses}


def arithmetic_examples(verify):
    # Construct the quotient polynomial as a product of two monic linear factors.
    roots = []
    for u in range(3):
        for v in range(u + 1, 3):
            if (u + v) % 3 == 0 and u * v % 3 == 5 % 3:
                roots.extend((u, v))
    verify(len(roots) == 2)
    # Enumerate the square classes separately, weighted by their fibre sizes.
    square = Counter((a * a % 25, int(a % 5 != 0)) for a in range(25))
    congruent = primitive = 0
    for (a, pa), (b, pb), (c, pc) in product(square, repeat=3):
        if (a + 5 * b) % 25 == (3 * c) % 25:
            count = square[a, pa] * square[b, pb] * square[c, pc]
            congruent += count
            if pa or pb or pc:
                primitive += count
    integral = sum(2 if a else 1 for a in range(2) if a * a == 3)
    verify(integral == primitive == 0)

    # The divisor coefficient and pulled back Cartier equation give the order.
    paths = []
    for s, t, start in product((0, 1), repeat=3):
        collapse = s | t
        end = start | collapse
        at_start = int(start == 0)
        pulled_back = int(end == 0)
        paths.append([s, t, start, end, at_start - pulled_back])
        verify((at_start - pulled_back == 1) == (collapse == 1 and not start))
    fibres = []
    for p in (2, 3, 5, 7):
        p_to_d = p
        for d in range(1, 6):
            c = p_to_d - 1
            # Strip prime divisors that could become units in the localisation.
            remaining = c
            while remaining % p == 0:
                remaining //= p
            split = int(remaining == 1)
            divisor = 2
            while divisor <= remaining and remaining % divisor:
                divisor += 1
            fibres.append([p, d, c, split, divisor if divisor <= remaining else 0])
            verify(remaining == c and (split == 1) == (p_to_d == 2))
            p_to_d *= p
    phases = []
    for multiplicity in range(1, 5):
        for steps in range(1, 9):
            numerator = Counter(range(steps))
            denominator = Counter(range(1, steps + 1))
            support = [(j, multiplicity) for j in (numerator - denominator)]
            support += [(j, -multiplicity) for j in (denominator - numerator)]
            verify(len(support) == 2)
            phases.append([multiplicity, steps, support])
    return {"split_norm": [roots, integral, congruent, primitive],
            "doubled_origin": paths, "unit_fibre": fibres, "repeated_phases": phases}


def run():
    jobs = {"frobenius": chain_census, "clock": bounded_walks, "kdv": spectral_oracle,
            "obstructions": arithmetic_examples}
    cli = argparse.ArgumentParser()
    cli.add_argument("--root", default=os.path.dirname(__file__))
    cli.add_argument("--section", choices=jobs)
    options = cli.add_mutually_exclusive_group()
    options.add_argument("--emit", action="store_true")
    options.add_argument("--check", action="store_true")
    arguments = cli.parse_args()
    if not sys.dont_write_bytecode:
        return 2
    try:
        locate(__file__)
        folder = locate(arguments.root, wants_directory=True)
        if not arguments.emit:
            with open(locate(os.path.join(folder, "CERTIFICATES.json")), "rb") as handle:
                original = handle.read()
    except OSError:
        print("path rejected")
        return 4
    selected = [arguments.section] if arguments.section else sorted(jobs)
    if not arguments.emit:
        try:
            reference = json.loads(original, parse_constant=reject_float, parse_float=reject_float)
            if not isinstance(reference, dict) or sorted(reference) != sorted(jobs) or encode(reference) != original:
                raise ValueError
        except (ValueError, TypeError):
            print("certificate rejected")
            return 3

    count = 0

    def verify(condition):
        nonlocal count
        if not condition:
            raise MathematicalFailure
        count += 1

    try:
        calculated = {key: jobs[key](verify) for key in selected}
    except MathematicalFailure:
        print("derivation rejected")
        return 3
    if not arguments.emit and encode(calculated) != encode({key: reference[key] for key in selected}):
        print("certificate rejected")
        return 3
    sys.stdout.buffer.write(encode({"checks": count, "certificate": calculated}))
    return 0


if __name__ == "__main__":
    sys.exit(run())
