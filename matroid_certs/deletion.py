"""Tutte recursion on the last element of a subset rank table."""


def deletion_contraction(ranks):
    """Return a sparse dict keyed by (x exponent, y exponent)."""
    if len(ranks) == 1:
        return {(0, 0): 1}
    half = len(ranks) // 2
    delete = deletion_contraction(ranks[:half])
    if ranks[half] == 0:
        return {(i, j + 1): v for (i, j), v in delete.items()}
    if ranks[half - 1] < ranks[-1]:
        return {(i + 1, j): v for (i, j), v in delete.items()}
    contract = deletion_contraction(tuple(r - 1 for r in ranks[half:]))
    for term, count in contract.items():
        delete[term] = delete.get(term, 0) + count
    return delete
