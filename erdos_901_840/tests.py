"""Small exhaustive comparisons and executable mutations of the formulae."""

import sys
from itertools import product
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
import check_contacts
import contacts
import peak


def direct(a):
    return [sum(x*y for i, x in enumerate(a) for j, y in enumerate(a) if i+j == k)
            for k in range(2*len(a)-1)]


def split(a, u, d):
    return [x*f for x in a for f in (d+u, d-u)]


def exhaustive():
    count = 0
    for a in product(range(4), repeat=4):
        if not any(a):
            continue
        c = direct(a)
        if peak.square(a) != c:
            raise ValueError("Parent square")
        for d in (3, 7):
            best = None
            for u in range(-d, d+1):
                r = direct(split(a, u, d))
                if list(peak.knots(c, u, d)) != r:
                    raise ValueError("Split identity")
                best = max(r) if best is None else min(best, max(r))
                count += 1
            if peak.optimum(c, d)[0][0] != best:
                raise ValueError("Grid minimax")
            count += 1
    return count


def mutated(module, old, new):
    """Compile one substitution in a private namespace. No source file changes."""
    src = Path(module.__file__).read_text()
    if src.count(old) != 1:
        raise ValueError(f"Ambiguous mutation {old}")
    ns = {}
    exec(compile(src.replace(old, new), "<mutation>", "exec"), ns)
    return ns


def mutations():
    changes = [
        ("'single': 1", "'single': 2"),
        ("'pair': 2", "'pair': 1"),
        ("'star': 3", "'star': 2"),
        ("'path': 3", "'path': 2"),
        ("left[2*w - 1] = -1", "left[2*w - 1] = 0"),
        ("-3 if kind", "-2 if kind"),
        ("'star' else -2", "'star' else -3"),
        ("'star' else -1", "'star' else 0"),
        ("left[3*w - 2] = 1", "left[3*w - 2] = 0"),
        ("2 * (-1)**j", "1 * (-1)**j"),
        ("(-1)**i * sum", "1 * sum"),
        ("return 1 - 2 * integral(a)", "return 1 - integral(a)"),
        ("+ integral(b)", "- integral(b)"),
    ]
    shapes = ('fork', 'chain', 'two', 'one')
    target = check_contacts.probability(4, shapes)
    if contacts.grouped(4, 1, 1, 1, 1) != target:
        raise ValueError("Unmutated link formula failed")
    for old, new in changes:
        if mutated(contacts, old, new)["grouped"](4, 1, 1, 1, 1) == target:
            raise ValueError(f"Surviving link mutation {new}")
    edits = [
        ("(den+u)**2", "(den-u)**2"),
        ("(den-u)**2", "(den+u)**2"),
        ("2*(den**2-u**2)", "2*(den**2+u**2)"),
        ("yield right*last", "yield left*last"),
        ("last = x", "last = 0"),
        ("yield middle*x", "yield middle*last"),
        ("yield left*x + right*last", "yield left*x"),
        ("last = 0", "last = 1"),
    ]
    a = [4, 7, 2]
    for old, new in edits:
        bad = mutated(peak, old, new)["knots"]
        if list(bad(direct(a), -2, 9)) == direct(split(a, -2, 9)):
            raise ValueError(f"Surviving knot mutation {new}")
    return len(changes)+len(edits)


if __name__ == "__main__":
    print(f"Exhaustive crosschecks {exhaustive()}, executable mutations rejected {mutations()}")
