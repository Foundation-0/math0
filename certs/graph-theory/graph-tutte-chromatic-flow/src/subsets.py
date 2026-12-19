"""Coefficient checks by inclusion-exclusion on edge occurrences."""

from itertools import combinations

from algebra import components


def specializations(n, edges):
    m = len(edges)
    chi = [0] * (n+1)
    phi = [0] * (m+1)
    for weight in range(m+1):
        for subset in combinations(edges, weight):
            c = components(n, subset)
            # Force equal endpoint colours on the selected edges.
            chi[c] += (-1)**weight
            # Permit flow only on the selected edges, including zero there.
            phi[weight-n+c] += (-1)**(m-weight)
    for p in (chi, phi):
        while len(p) > 1 and p[-1] == 0:
            p.pop()
    return chi, phi
