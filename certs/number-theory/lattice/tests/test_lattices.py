"""Brute-force checks on small forms and contacts from every Leech shape."""

from itertools import product

from lattice_certs.certificate import decode, make_witness
from lattice_certs.gram import bareiss, sphere
from lattice_certs.lattices import check_lattice_witnesses


def run_tests():
    for a, b, c in product(range(1, 6), range(-4, 5), range(1, 6)):
        det = a * c - b * b
        if det <= 0:
            continue
        matrix = [[a, b], [b, c]]
        # Completing the square gives det*x² <= 10*c and det*y² <= 10*a.
        reference = []
        for x, y in product(range(-7, 8), repeat=2):
            norm = a * x * x + 2 * b * x * y + c * y * y
            if norm <= 10:
                reference.append((norm, (x, y)))
        if bareiss(matrix) != det or sorted(sphere(matrix, 10)) != sorted(reference):
            raise RuntimeError(f"binary form mismatch for {matrix}")

    rows = decode(make_witness())
    octad = [2 * ((rows[0][0] >> i) & 1) for i in range(24)]
    for contact in ([-4, 4] + [0] * 22, octad, [-3] + [1] * 23):
        check_lattice_witnesses(rows[0] + contact + rows[2])
    # Flipping a single octad sign preserves norm and residues, breaks the sum.
    octad[0] *= -1
    try:
        check_lattice_witnesses(rows[0] + octad + rows[2])
    except ValueError as error:
        if str(error) == "wrong Leech coordinate sum":
            return
        raise
    raise RuntimeError("accepted an octad with one negative entry")
