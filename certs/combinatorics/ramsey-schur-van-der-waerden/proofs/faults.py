"""Small changes to production algorithms, isolated from the verification pass."""

from unittest.mock import patch

from . import arithmetic, erdos, ramsey


def producer_mutations():
    circulant = ramsey._circulant
    cliques = ramsey._cliques
    masks = arithmetic._masks
    maximum = erdos.maximum

    def omit_diameters(n, steps):
        return circulant(n, steps - {n // 2} if n % 2 == 0 else steps)

    def ignore_last(rows):
        return cliques([row & ((1 << (len(rows) - 1)) - 1) for row in rows[:-1]])

    def distinct_addends(n, length):
        groups = masks(n, length)
        if length is None:
            return [[m for m in group if m.bit_count() == 3] for group in groups]
        return groups

    def skip_end(n, length):
        groups = masks(n, length)
        if length == 4:
            groups[-1] = []
        return groups

    def allow_equality(k):
        n = maximum(k)
        return n + int(2 * erdos.comb(n + 1, k) == 1 << erdos.comb(k, 2))

    def truncate(x):
        shift = max(0, x.bit_length() - 24)
        return x >> shift << shift if x < 1 << 128 else '+inf'

    for module, name, faulty in (
        (ramsey, '_circulant', omit_diameters),
        (ramsey, '_cliques', ignore_last),
        (arithmetic, '_masks', distinct_addends),
        (arithmetic, '_masks', skip_end),
        (erdos, 'maximum', allow_equality),
        (erdos, 'round32', truncate),
    ):
        with patch.object(module, name, faulty):
            changed = module.generate()
        yield module, faulty.__name__, changed
