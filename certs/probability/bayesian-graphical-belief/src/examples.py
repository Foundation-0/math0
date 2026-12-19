"""Small, deterministic finite distributions for exhaustive checks."""
import sys
from fractions import Fraction as Q
from itertools import product
from pathlib import Path

if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parent))

from inference import Factor, Model


def binary_cpt(child, parents, probabilities):
    """P(child=1 | parents) in lexicographic parent order, last bit fastest."""
    if len(probabilities) != 2 ** len(parents):
        raise ValueError("one probability per parent configuration required")
    values = []
    for p in probabilities:
        if type(p) not in (int, Q) or not 0 <= p <= 1:
            raise ValueError("expected a rational probability")
        values.extend((1 - p, p))
    return Factor((*parents, child), values)


def bayes(rows):
    """Validate the topological order while building binary conditional tables."""
    names, factors = {}, []
    for child, parents, probabilities in rows:
        if child in names or not set(parents) <= names.keys():
            raise ValueError("a parent must precede its child")
        names[child] = 2
        factors.append(binary_cpt(child, parents, probabilities))
    return Model(names, factors)


def chain():
    names = tuple("ABCDEF")
    rows = [(names[0], (), [Q(2, 5)])]
    rows.extend((b, (a,), [Q(1, 8), Q(4, 5)]) for a, b in zip(names, names[1:]))
    return bayes(rows)


def branch():
    cards = dict(A=3, B=2, C=4, D=2, E=3, F=2)
    edges = ("AB", "AC", "BD", "BE", "CF")
    tables = []
    for k, (a, b) in enumerate(edges):
        values = [Q(1 + (i * (j + 2) + j + k) % 7, k + 3)
                  for i, j in product(range(cards[a]), range(cards[b]))]
        tables.append(Factor((a, b), values))
    tables.append(Factor(("A",), (Q(1, 5), Q(1, 2), Q(3, 10))))
    return Model(cards, tables)


def collider():
    return bayes([
        ("A", (), [Q(3, 7)]), ("B", (), [Q(2, 11)]),
        ("C", ("A", "B"), [Q(1, 5), Q(2, 3), Q(4, 7), Q(7, 8)]),
        ("D", ("C",), [Q(2, 5), Q(3, 5)]),
        ("E", ("C",), [Q(3, 8), Q(7, 8)]),
    ])


def parity():
    return bayes([
        ("A", (), [Q(1, 2)]), ("B", (), [Q(1, 2)]),
        ("C", ("A", "B"), [0, 1, 1, 0]),
        ("D", ("C",), [1, 0]),
    ])


def diamond():
    return bayes([
        ("A", (), [Q(3, 10)]),
        ("B", ("A",), [Q(1, 6), Q(5, 6)]),
        ("C", ("A",), [Q(2, 5), Q(4, 5)]),
        ("D", ("B", "C"), [Q(1, 20), Q(2, 3), Q(3, 5), Q(33, 40)]),
    ])


def alarm():
    return bayes([
        ("intrusion", (), [Q(1, 1000)]), ("quake", (), [Q(1, 500)]),
        ("alarm", ("intrusion", "quake"),
         [Q(1, 1000), Q(29, 100), Q(94, 100), Q(95, 100)]),
        ("call1", ("alarm",), [Q(1, 20), Q(9, 10)]),
        ("call2", ("alarm",), [Q(1, 100), Q(7, 10)]),
    ])


def asia():
    return bayes([
        ("travel", (), [Q(1, 100)]), ("smoke", (), [Q(1, 2)]),
        ("tb", ("travel",), [Q(1, 100), Q(1, 20)]),
        ("cancer", ("smoke",), [Q(1, 100), Q(1, 10)]),
        ("bronchitis", ("smoke",), [Q(3, 10), Q(3, 5)]),
        ("either", ("tb", "cancer"), [0, 1, 1, 1]),
        ("scan", ("either",), [Q(1, 20), Q(49, 50)]),
        ("dyspnea", ("either", "bronchitis"),
         [Q(1, 10), Q(4, 5), Q(7, 10), Q(9, 10)]),
    ])


def grid(side):
    """Ising edge weights and spatially varying external fields."""
    cards = {f"x{i}{j}": 2 for i, j in product(range(side), repeat=2)}
    factors = []
    for i, j in product(range(side), repeat=2):
        v = f"x{i}{j}"
        factors.append(Factor((v,), (1, Q(2 + (i + 2 * j) % 3, 3))))
        for u in (f"x{i+1}{j}", f"x{i}{j+1}"):
            if u in cards:
                factors.append(Factor((v, u), (3, 1, 1, 3)))
    return Model(cards, factors)


def ring():
    return Model(dict.fromkeys("ABCD", 2),
                 [Factor((a, b), (5, 2, 2, 2)) for a, b in ("AB", "BC", "CD", "DA")])


def inference_cases():
    """Each entry exercises both the joint partition and conditional inference."""
    return (
        ("chain", chain(), {"B": 0, "F": 1}),
        ("branch", branch(), {"D": 1, "C": 2}),
        ("collider", collider(), {"E": 1}),
        ("parity", parity(), {"D": 0}),
        ("diamond", diamond(), {"D": 1}),
        ("alarm", alarm(), {"call1": 1, "call2": 1}),
        ("asia", asia(), {"scan": 1, "dyspnea": 1}),
        ("grid2", grid(2), {"x00": 1}),
        ("grid3", grid(3), {"x00": 1, "x22": 0}),
        ("ring", ring(), {"C": 0}),
    )
