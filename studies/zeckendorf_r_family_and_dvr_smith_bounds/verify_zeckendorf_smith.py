"""Exact verification by block budgets and Smith coordinates."""

import argparse
import hashlib
import itertools
import json
import os
from pathlib import Path
import stat
import sys

FILES = (
    "README.md", "MANUSCRIPT.md", "verify_zeckendorf_smith.py",
    "independent_oracle.py", "mutate_zeckendorf_smith.py", "verify_bundle.py",
    "CERTIFICATES.json", "BUNDLE_RECEIPT.json", "SHA256SUMS.txt",
)


class MathReject(Exception):
    pass


class CertReject(Exception):
    pass


class GuardReject(Exception):
    pass


def require(condition, reason):
    if not condition:
        raise MathReject(reason)


def inspect_path(path, directory):
    path = Path(path)
    if not path.is_absolute():
        path = Path.cwd().joinpath(path)
    current = Path(path.anchor)
    if not stat.S_ISDIR(os.lstat(current).st_mode):
        raise GuardReject("invalid anchor")
    for position, component in enumerate(path.parts[1:], 2):
        current = current.joinpath(component)
        mode = os.lstat(current).st_mode
        want_dir = position < len(path.parts) or directory
        if not (stat.S_ISDIR(mode) if want_dir else stat.S_ISREG(mode)):
            raise GuardReject("invalid path component")
    return path


def checked_root(root):
    inspect_path(__file__, False)
    root = inspect_path(root, True)
    if set(os.listdir(root)) != set(FILES):
        raise GuardReject("file inventory")
    for name in FILES:
        inspect_path(root.joinpath(name), False)
    return root


def encode(value):
    return (json.dumps(value, sort_keys=True, separators=(",", ":")) + "\n").encode("ascii")


def reject_float(token):
    raise CertReject("noninteger JSON number")


def verify_certificate(path, expected):
    raw = path.read_bytes()
    try:
        parsed = json.loads(raw.decode("utf-8", errors="strict"),
                            parse_float=reject_float, parse_constant=reject_float)
        mismatch = parsed != expected or raw != encode(expected)
    except (ValueError, RecursionError) as error:
        raise CertReject("invalid UTF-8 or JSON") from error
    if mismatch:
        raise CertReject("certificate differs from recomputed evidence")


def fib(index):
    left, right = 0, 1
    for _ in range(index):
        left, right = right, left + right
    return left


def window(n):
    return fib(n + 2)


def in_prefix(value, cutoff):
    return 0 <= value < cutoff


def compatible(left, right):
    return not (left & right or (left << 1) & right or left & (right << 1))


def block_capacity(budget):
    return fib(budget + 1)


def exchange_gain(a, b):
    return fib(a - 2) * fib(b - 2)


def nontrivial(size):
    return size >= 2


def block_words(weights, start, length):
    result = [(0, 0)]
    earlier = result
    for site in range(start, start + length):
        result, earlier = result + [
            (value + weights[site], bits | (1 << site)) for value, bits in earlier
        ], result
    return result


def place(weights, budgets):
    cursor = 0
    families = []
    for budget in budgets:
        families.append(block_words(weights, cursor, max(0, budget - 1)))
        cursor += budget
    return families


def union_sums(families, cutoff, full):
    sums = set()
    for choice in itertools.product(*families):
        total, used = 0, 0
        for value, bits in choice:
            require(in_prefix(value, cutoff) and compatible(used, bits), "word compatibility")
            total += value
            used |= bits
        require(in_prefix(total, full) and total not in sums, "sumset injection")
        sums.add(total)
    return sums


def budget_vectors(total, length, floor):
    if length == 1:
        if total >= floor:
            yield (total,)
        return
    for first in range(floor, total - floor * (length - 1) + 1):
        for tail in budget_vectors(total - first, length - 1, floor):
            yield (first, *tail)


def best_product(budget, rank, floor):
    if floor == 0:
        smallest = 0
    else:
        smallest = next(a for a in range(budget + 1) if nontrivial(block_capacity(a)))
    rows = [0] * (budget + 1)
    rows[0] = 1
    for _ in range(rank):
        rows = [max((rows[b - a] * block_capacity(a)
                     for a in range(smallest, b + 1)), default=0)
                for b in range(budget + 1)]
    return rows[budget]


def count_product(values):
    answer = 1
    for value in values:
        answer *= value
    return answer


def zeckendorf():
    require([fib(i) for i in range(8)] == [0, 1, 1, 2, 3, 5, 8, 13], "Fibonacci seeds")
    require(not compatible(1, 1) and not compatible(1, 2) and compatible(1, 4),
            "overlap and adjacency")
    require(not in_prefix(3, 3) and in_prefix(2, 3), "strict prefix")
    require(not nontrivial(1) and nontrivial(2), "nontrivial threshold")
    for a, b in itertools.product(range(3, 20), repeat=2):
        require(2 * fib(a + b - 1) - fib(a + 1) * fib(b + 1) == exchange_gain(a, b) > 0,
                "exchange identity")

    regions, maxima = [], []
    for n in range(8):
        weights = [fib(i) for i in range(2, n + 2)]
        full = window(n)
        legal = block_words(weights, 0, n)
        require(sorted(value for value, _ in legal) == list(range(full)), "full window")
        for rank in range(2, 6):
            region = set()
            for budgets in budget_vectors(n + 1, rank, 0):
                families = place(weights, budgets)
                caps = tuple(map(block_capacity, budgets))
                require(tuple(map(len, families)) == caps, "block capacity")
                require(len(union_sums(families, full, full)) == count_product(caps),
                        "full block witness")
                region.update(itertools.product(*(range(1, cap + 1) for cap in caps)))
            regions.append([n, rank, len(region), hashlib.sha256(encode(sorted(region))).hexdigest()])

            if n + 1 < 2 * rank:
                require(all(not all(map(nontrivial, row)) for row in region), "infeasible box")
                continue
            best = (1 << (rank - 1)) * fib(n + 4 - 2 * rank)
            require(best_product(n + 1, rank, 2) == best, "product optimum")
            require(best_product(n + 1, rank, 0) == full > best, "singleton control")
            lower = fib(n + 1)
            cropped = best_product(n, rank, 2)
            require(cropped < best, "cutoff control")
            budgets = (n + 3 - 2 * rank,) + (2,) * (rank - 1)
            families = place(weights, budgets)
            for cutoff in range(lower + 1, full + 1):
                sums = union_sums(families, cutoff, full)
                require(0 in sums and len(sums) == best, "prefix witness")
            witness = [sorted(value for value, _ in family) for family in families]
            maxima.append([n, rank, lower + 1, full, best, cropped, full, witness])
    require(union_sums(place([1, 2, 3], (2, 2)), 4, 5) == {0, 1, 3, 4},
            "sum outside the summand prefix")
    return {"regions": regions, "maxima": maxima}


def integer_factor(base, exponent):
    result = 1
    for _ in range(exponent):
        result *= base
    return result


def order_at(value, prime, limit):
    for exponent in range(limit):
        if value % prime:
            return exponent
        value //= prime
    return limit


def truncate(depth, exponent):
    return min(depth, exponent)


def primitive(column, prime):
    return any(value % prime for value in column)


def admissible(rank, delta):
    return delta == 0 or rank > 1


def loss_bound(h, delta):
    cap = len(h) * h[-1] - sum(h)
    return min(delta, cap)


def allocate(h, delta):
    remaining = delta
    costs = []
    for level in h[:-1]:
        spent = min(remaining, h[-1] - level)
        costs.append(spent)
        remaining -= spent
    if costs:
        costs[0] += remaining
    return costs


def frame_loss(prime, depth, exponents, delta):
    rank = len(exponents)
    h = [truncate(depth, exponent) for exponent in exponents]
    costs = allocate(h, delta)
    columns = []
    for j in range(rank):
        column = [0] * rank
        column[-1] = 1
        if j < rank - 1:
            column[j] = integer_factor(prime, costs[j])
        columns.append(column)
    require(all(primitive(column, prime) for column in columns), "frame primitivity")

    # Subtracting the last column from each earlier column diagonalizes the frame.
    diagonal = [columns[j][j] - columns[-1][j] for j in range(rank - 1)] + [columns[-1][-1]]
    require(all(columns[j][i] - columns[-1][i] == (diagonal[j] if i == j else 0)
                for i in range(rank) for j in range(rank - 1)), "diagonal factorization")
    determinant = count_product(diagonal)
    require(determinant != 0 and order_at(determinant, prime, delta + 1) == delta,
            "prescribed determinant valuation")

    contents = []
    for column in columns:
        actual = min(order_at(integer_factor(prime, e) * entry, prime, depth)
                     for e, entry in zip(exponents, column))
        clipped = min(order_at(integer_factor(prime, level) * entry, prime, depth)
                      for level, entry in zip(h, column))
        require(actual == clipped <= h[-1], "truncation and primitive bound")
        contents.append(actual)
    require(sum(contents) <= delta + sum(h), "determinant bound")
    loss = sum(contents) - sum(h)
    require(loss == loss_bound(h, delta), "attained loss")
    return loss


def frame_determinant(frame):
    return (frame[0][0] * (frame[1][1] * frame[2][2] - frame[1][2] * frame[2][1])
            - frame[0][1] * (frame[1][0] * frame[2][2] - frame[1][2] * frame[2][0])
            + frame[0][2] * (frame[1][0] * frame[2][1] - frame[1][1] * frame[2][0]))


def sampled_loss(prime, depth, h, frame, determinant):
    delta = order_at(abs(determinant), prime, 16)
    contents = []
    for column in zip(*frame):
        image = [integer_factor(prime, level) * entry for level, entry in zip(h, column)]
        contents.append(min(order_at(entry, prime, depth) for entry in image))
    loss = sum(contents) - sum(h)
    require(loss <= loss_bound(h, delta), "sampled frame bound")
    return delta, loss


def smith():
    require([truncate(2, e) for e in (0, 2, 3)] == [0, 2, 2], "truncation")
    require(not primitive([0, 4], 2) and primitive([2, 3], 2), "primitive threshold")
    require(not admissible(1, 1) and admissible(1, 0) and admissible(2, 1), "rank-one domain")
    require(order_at(45, 3, 5) == 2 and order_at(0, 3, 5) == 5, "valuation")
    rows = []
    for prime, rank in itertools.product((2, 3, 5, 7), range(1, 7)):
        cases = []
        within = 0
        for profile, depth in itertools.product(range(4), range(7)):
            exponents = [profile + i * (profile + 1) for i in range(rank)]
            h = [truncate(depth, exponent) for exponent in exponents]
            capacity = rank * h[-1] - sum(h)
            for delta in range(9):
                if admissible(rank, delta):
                    result = frame_loss(prime, depth, exponents, delta)
                    cases.append([profile, depth, delta, result])
                    within += delta <= capacity
        above = len(cases) - within
        require(within > 0 and (above > 0) == (rank > 1), "coverage of determinant regimes")
        rows.append([prime, rank, len(cases), within, above, hashlib.sha256(encode(cases)).hexdigest()])
    require(frame_loss(2, 2, [0, 2], 2) == 2, "rank-two example")
    # Independent rank-three checks on sampled frames, plus a primitivity contrast.
    for prime in (2, 3, 5, 7):
        depth = 2
        h = [0, 1, 2]
        entries = [0, 1, prime, prime * prime]
        columns = [(a, b, 1) for a in entries for b in entries]
        best = {}
        for trial in itertools.product(columns, repeat=3):
            frame = [[trial[j][i] for j in range(3)] for i in range(3)]
            determinant = frame_determinant(frame)
            if determinant == 0:
                continue
            delta, loss = sampled_loss(prime, depth, h, frame, determinant)
            best[delta] = max(best.get(delta, -1), loss)
        for delta in range(4):
            require(best.get(delta) == loss_bound(h, delta), "rank-three maximum")
        for trial in itertools.product((0, 1), repeat=9):
            frame = [list(trial[0:3]), list(trial[3:6]), list(trial[6:9])]
            determinant = frame_determinant(frame)
            if determinant == 0 or not all(primitive(column, prime) for column in zip(*frame)):
                continue
            sampled_loss(prime, depth, h, frame, determinant)
        # Primitivity contrast: M = I, depth 1, V = diag(prime, 1) breaks the bound.
        contrast = [(prime, 0), (0, 1)]
        contents = [min(order_at(entry, prime, 1) for entry in column) for column in contrast]
        require(not primitive(list(contrast[0]), prime), "contrast column is nonprimitive")
        require(sum(contents) == 1 > loss_bound([0, 0], 1), "primitivity contrast")
    return rows


def run_math():
    return {"zeckendorf": zeckendorf(), "smith": smith()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", default=".")
    parser.add_argument("--math-only", action="store_true")
    parser.add_argument("--trace-stage", action="store_true")
    args = parser.parse_args()
    try:
        root = checked_root(args.root)
    except (OSError, GuardReject) as error:
        print(f"GUARD-REJECT {error}", file=sys.stderr)
        return 12
    if args.trace_stage:
        print("STAGE math", flush=True)
    try:
        result = run_math()
    except MathReject as error:
        print(f"MATH-REJECT {error}", file=sys.stderr)
        return 10
    if not args.math_only:
        if args.trace_stage:
            print("STAGE certificate", flush=True)
        try:
            verify_certificate(root.joinpath("CERTIFICATES.json"), result)
        except CertReject as error:
            print(f"CERT-REJECT {error}", file=sys.stderr)
            return 11
    sys.stdout.buffer.write(encode(result))
    return 0


if __name__ == "__main__":
    sys.exit(main())
