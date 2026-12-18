"""Exhaust coverage intervals by successive binary decisions."""

from collections import Counter


def search(start, cap):
    best = 0
    answers = []

    def branch(n, support, covered, one, two, stop):
        nonlocal best, answers
        if stop is not None:
            if stop <= best:
                return
            if stop == n:
                if n - 1 > best:
                    best = n - 1
                    answers = []
                answers.append(support)
                return

        bit = 1 << n
        if n < start or bit & covered:
            branch(n + 1, support, covered, one, two, stop)
        # Mixed unordered pairs increment the count by two. For cap four,
        # a diagonal also uses a slot. For cap five it has a separate slot.
        mixed = support << n
        all_new = mixed | (1 << (2 * n))
        slots = mixed if cap == 5 else all_new
        overflow = slots & two & (-1 << start)
        if overflow:
            limit = (overflow & -overflow).bit_length() - 1
            stop = limit if stop is None else min(stop, limit)
        if stop == n:
            return
        branch(n + 1, support | bit, covered | all_new, one | slots,
               two | (one & slots), stop)

    branch(1, 1, 1, int(cap == 4), 0, None)
    return best, [[i for i in range(best + 1) if mask >> i & 1] for mask in answers]


def validate(word, cap, start, end):
    if not word or word[0] != 0 or sorted(set(word)) != word or word[-1] > end:
        raise AssertionError("invalid normalised support")
    r = Counter(a + b for a in word for b in word)
    if not all(1 <= r[i] <= cap for i in range(start, end + 1)) or r[end + 1] <= cap:
        raise AssertionError("coverage, cap or next coefficient")


def verify():
    table = []
    for b, last in ((4, 15), (5, 8)):
        for m in range(last + 1):
            n, words = search(m, b)
            for word in words:
                validate(word, b, m, n)
            table.append([b, m, n, len(words)])
    return table
