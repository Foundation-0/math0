"""Finite rank oracles, represented by tuples indexed by subset masks."""

from itertools import combinations


def _ground(ranks):
    full = len(ranks) - 1
    if full < 0 or full & (full + 1):
        raise ValueError("rank table must have length a power of two")
    return full


def _bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def check_ranks(ranks):
    """Check integer rank axioms, including every local submodular square.

    Adding one element increases rank by zero or one. A square says that
    this increment can only decrease as the starting set grows by one
    more element. Telescoping along chains proves submodularity for all
    pairs of subsets, including pairs with arbitrarily long differences.
    """
    full = _ground(ranks)
    if ranks[0] != 0 or any(type(r) is not int for r in ranks):
        raise ValueError("require integer ranks and rank(empty)=0")
    for mask, r in enumerate(ranks):
        rest = full ^ mask
        while rest:
            i = rest & -rest
            rest ^= i
            ri = ranks[mask | i]
            if ri - r not in (0, 1):
                raise ValueError(f"rank increment at {mask} + {i}")
            for j in _bits(rest):
                if ri + ranks[mask | j] < r + ranks[mask | i | j]:
                    raise ValueError(f"submodularity at {mask} + {i}, {j}")


def dual(ranks):
    """Construct the dual rank function on the same labeled ground set."""
    full = _ground(ranks)
    return tuple(i.bit_count() + ranks[full ^ i] - ranks[full]
                 for i in range(full + 1))


def minor(ranks, contract=0, delete=0):
    """Contract and delete disjoint masks, keeping survivors in label order."""
    full = _ground(ranks)
    if (type(contract) is not int or type(delete) is not int or
            contract & delete or (contract | delete) & ~full):
        raise ValueError("expected disjoint contraction and deletion masks in E")
    image = [contract]
    for bit in _bits(full ^ contract ^ delete):
        image += [m | bit for m in image]
    return tuple(ranks[m] - ranks[contract] for m in image)


def _exchange(bases, n):
    # For I = B - e, every B' containing e already meets the extensions
    # of I. For B' without e, meeting them is exactly the exchange axiom.
    # Bit i of 'incident' refers to the i-th basis, not a ground element.
    if not bases or len({b.bit_count() for b in bases}) != 1:
        raise ValueError("expected nonempty equicardinal basis family")
    incident = {1 << i: 0 for i in range(n)}
    extensions = {}
    for i, basis in enumerate(bases):
        for e in _bits(basis):
            incident[e] |= 1 << i
            face = basis ^ e
            extensions[face] = extensions.get(face, 0) | e
    for face, allowed in extensions.items():
        covered = 0
        for e in _bits(allowed):
            covered |= incident[e]
        if covered != (1 << len(bases)) - 1:
            raise ValueError(f"basis exchange fails at face {face}")


def _elimination(circuits):
    for c1, c2 in combinations(circuits, 2):
        for bit in _bits(c1 & c2):
            allowed = (c1 | c2) ^ bit
            if not any(c & allowed == c for c in circuits):
                raise ValueError(f"circuit elimination fails at {c1}, {c2}, {bit}")


def _families(ranks):
    bases = []
    circuits = []
    for mask, r in enumerate(ranks):
        size = mask.bit_count()
        if size == r == ranks[-1]:
            bases.append(mask)
        if size == r + 1 and all(ranks[mask ^ i] == r for i in _bits(mask)):
            circuits.append(mask)
    _exchange(bases, _ground(ranks).bit_length())
    _elimination(circuits)
    return bases, circuits


def certify_axioms(ranks):
    """Verify primal and dual families, involution and minor identities."""
    check_ranks(ranks)
    other = dual(ranks)
    check_ranks(other)
    full = _ground(ranks)
    bases, circuits = _families(ranks)
    cobases, _ = _families(other)
    if dual(other) != tuple(ranks) or {full ^ b for b in bases} != set(cobases):
        raise ValueError("dual mismatch")
    for bit in _bits(full):
        if (minor(other, contract=bit) != dual(minor(ranks, delete=bit)) or
                minor(other, delete=bit) != dual(minor(ranks, contract=bit))):
            raise ValueError(f"duality of minors fails at {bit}")
    return len(bases), len(circuits)
