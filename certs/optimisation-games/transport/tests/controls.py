"""Additional valid inputs to prevent acceptance by fixture matching."""

from fractions import Fraction as Q

from transport_certs.generate import decomposition, general


def _gauge(data, shift):
    rows = []
    for line in data.decode("ascii").splitlines():
        field, *values = line.split()
        # Shift full potentials by ±t and convex potentials by ∓t/2.
        changes = {"f": shift, "g": -shift, "psi": -shift / 2, "conjugate": shift / 2}
        if field in changes:
            line = " ".join([field, *(str(Q(x) + changes[field]) for x in values)])
        rows.append(line + "\n")
    return "".join(rows).encode("ascii")


def controls(docs):
    """Transport under gauge changes and relabellings, plus boundary cases."""
    for stem, data in sorted(docs.items()):
        if stem.startswith("birkhoff"):
            lines = data.splitlines(keepends=True)
            yield "reversed-" + stem, b"".join(lines[:3] + lines[3:][::-1])
        else:
            yield "shift-" + stem, _gauge(data, Q(-5, 7))
    for n in range(3, 9):
        yield f"barycentre{n}", decomposition([[Q(1, n)] * n for _ in range(n)])
    # These products exceed signed 64-bit range.
    large = 999999999999999989
    yield "large", general([Q(1, large), Q(large-1, large)], [1], [[large-1], [large-1]])
    yield "singleton", general([1], [1], [[-7]])
    yield "full", general([Q(1, 32)] * 32, [Q(1, 32)] * 32,
                          [[(i - j)**2 for i in range(32)] for j in range(32)])
    yield "tied", (
        b"OT1 line1 2 2\nmu 1/2 1/2\nnu 1/2 1/2\ncost 2 3 1 2\n"
        b"plan 0 1/2 1/2 0\nf 0 -1\ng 2 3\nvalue 2\nx 0 1\ny 2 3\n"
        b"northwest 1/2 0 0 1/2\nreference 2\n"
    )
