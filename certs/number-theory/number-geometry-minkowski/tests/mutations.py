"""Run single-site source mutants against small independent mathematical probes.

Only the local functions and literal substitutions below are compiled. A changed
answer or a failed mathematical precondition kills a mutant. A compiler error,
an ambiguous substitution or an unexpected exception fails the suite itself.
"""

import inspect
import sys
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import comb
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
import geometry
import reduction
import roots


def ball_probe(f):
    for g, bound in [([[2, -1], [-1, 2]], 6), ([[1, 2], [2, 5]], 2)]:
        def q(x, y):
            return g[0][0]*x*x + 2*g[0][1]*x*y + g[1][1]*y*y
        expected = sorted((q(x, y), (x, y)) for x, y in product(range(-4, 5), repeat=2)
                          if 0 < q(x, y) <= bound)
        if sorted(f(g, bound)) != expected:
            return False
    return True


def coset_probe(f):
    shells = sorted((x*x + y*y, (x, y)) for x, y in product(range(-3, 4), repeat=2)
                    if 0 < x*x + y*y <= 10)
    # An antipodal pair may be the first two tied vectors in traversal order.
    reordered = sorted(shells, key=lambda item: (item[0], abs(sum(item[1]))))
    if f(reordered, 2)[-1]["relevant"]:
        return False
    return f(shells, 2) == [
        dict(mask=1, minimum=1, vectors=[[-1, 0], [1, 0]], relevant=True),
        dict(mask=2, minimum=1, vectors=[[0, -1], [0, 1]], relevant=True),
        dict(mask=3, minimum=2, vectors=[[-1, -1], [-1, 1], [1, -1], [1, 1]], relevant=False),
    ]


def conditions_probe(f):
    for a, b, mu, delta, method in product((2, 4), (1, 2, 3, 4),
                                           (Q(-3, 4), Q(-1, 2), Q(0), Q(1, 2), Q(2, 3)),
                                           (Q(3, 4), Q(99, 100)), ("gauss", "lll")):
        accepted = True
        try:
            f([[1, 0], [mu, 1]], [Q(a), Q(b)], method, delta)
        except ValueError:
            accepted = False
        threshold = 1 if method == "gauss" else delta
        if accepted != (2*abs(mu) <= 1 and b + a*mu**2 >= a*threshold):
            return False
    return True


def size_probe(f):
    u = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
    mu = [[1, 0, 0], [Q(1, 3), 1, 0], [Q(9, 4), Q(-5, 3), 1]]
    f(u, mu, 2)
    return u == [[1, 0, -3], [0, 1, 2], [0, 0, 1]] and mu[2] == [Q(-1, 12), Q(1, 3), 1]


def reeve_probe(f):
    for t, r in product(range(1, 6), (1, 2, 7, 19)):
        i, b = f(r, t)
        if i + b != comb(t+3, 3) + (r-1)*comb(t+1, 3):
            return False
        if i != comb(t-1, 3) + (r-1)*comb(t+1, 3):
            return False
    return True


def cube_probe(f):
    for n in (2, 3):
        b = geometry._diagonal(n, 1)
        for width, face, count in [(1, "open", 0), (1, "closed", 3**n - 1),
                                   (Q(3, 2), "open", 3**n - 1)]:
            r = f("trial", b, geometry._diagonal(n, width), "box", face)
            if (r["inside_count"] != count or Q(r["volume"]) != (2*width)**n
                    or r["minima"] != [str(Q(1, width))]*n or r["second_ratio"] != "1"
                    or r["comparison"] != ("equal" if width == 1 else "strict")):
                return False
    return True


def polygon_probe(f):
    vertices = [[0, 0], [5, 0], [5, 2], [2, 2], [2, 5], [0, 5]]
    for t in (1, 2, 3):
        i, b = f(vertices, t)
        if i + b != (5*t + 1)**2 - (3*t)**2 or b != 20*t:
            return False
    return True


def projection_probe(f):
    # Hexagonal lattice and a basis whose second vector is strictly shorter.
    for mu, lengths, solutions in [
        (Q(-1, 2), [Q(2), Q(3, 2)], [(2, 6), (Q(3, 2), 2)]),
        (Q(1, 3), [Q(9), Q(1)], [(2, 2), (1, 2)]),
    ]:
        for i, (best, count) in enumerate(solutions):
            norm, z, mult = f([[1, 0], [mu, 1]], lengths, i)
            x, y = z if i == 0 else (0, z[0])
            cost = lengths[1]*y*y + (lengths[0]*(x + mu*y)**2 if i == 0 else 0)
            if cost != best or (norm, mult) != (best, count):
                return False
    return True


def cases():
    yield roots.form, lambda f: f([[4, -1], [-1, 7]], [3, -2]) == 76, {
        "x * y * a": ["x * x * a", "y * a", "x * y", "x * y + a", "x * y * abs(a)"],
    }
    yield roots.mask, lambda f: f([-3, -2, 0, 5, 7, 2]) == 25, {
        "x & 1": ["x & 2", "x | 1", "x > 0", "x != 0", "x % 3"],
        "<< i": [">> i", "<< (i + 1)", "<< (len(z) - i - 1)"],
    }
    yield roots.density, lambda f: all(
        f(n, 2, det) == dict(pi_power=m, squared_coefficient=coeff)
        for n, det, m, coeff in [(3, 4, 1, "1/18"), (6, 3, 3, "1/6912")]), {
        "n // 2": ["(n + 1) // 2", "n - 1", "n % 2"],
        "2**(m + 1)": ["2**m", "2**n", "m + 1"],
        "factorial(m)": ["factorial(n)", "factorial(m-1)", "m"],
        "unit**2": ["unit", "unit**n", "1"],
        "Q(minimum) / 4": ["Q(minimum) / 2", "Q(minimum)", "Q(1, 4)"],
        "**n / det": ["**n * det", "**(n-1) / det", "**n / det**2"],
    }
    yield roots.ball, ball_probe, {
        "remaining < budget": ["remaining <= budget", "remaining == budget", "remaining > 0"],
        "budget - remaining": ["remaining", "budget", "budget + remaining"],
        "a * b": ["a + b", "a", "b", "-a * b"],
        "isqrt(remaining // w)": ["isqrt(remaining // w) - 1", "0", "isqrt(remaining) // w"],
        "radius + offset": ["radius - offset", "radius", "radius + offset - 1"],
        "radius - offset": ["radius + offset", "radius", "radius - offset - 1"],
        "range(low, high + 1)": ["range(low, high)", "range(low + 1, high + 1)"],
    }
    yield roots._cosets, coset_probe, {
        "len(vectors) == 2": ["len(vectors) >= 2", "len(vectors) < 2", "len(vectors) == 1"],
        "q == best": ["q >= best", "q != best", "q < best"],
        "1 << n": ["(1 << n) - 1", "n", "1 << (n-1)"],
    }
    yield reduction._check_conditions, conditions_probe, {
        "abs(mu[i][j]) <= HALF": ["mu[i][j] <= HALF", "abs(mu[i][j]) < HALF",
                                  "abs(mu[i][j]) <= 1", "mu[i][j] >= -HALF"],
        "delta * norms[i - 1] <= rhs": ["norms[i - 1] <= rhs", "delta * norms[i - 1] < rhs",
                                        "delta * norms[i] <= rhs", "True"],
        "norms[i] + mu": ["norms[i] - mu", "norms[i - 1] + mu", "mu"],
        "** 2 * norms[i - 1]": ["** 2 * norms[i]", "* norms[i - 1]", "** 2", "** 3 * norms[i - 1]"],
        'algorithm == "gauss"': ['algorithm == "lll"', "False", "True"],
    }
    yield reduction._size_reduce, size_probe, {
        "range(i - 1, -1, -1)": ["range(i)", "range(i - 1, 0, -1)", "range(i - 2, -1, -1)"],
        "round(mu[i][j])": ["int(mu[i][j])", "round(abs(mu[i][j]))", "-round(mu[i][j])"],
        "q * row[j]": ["row[j]", "q * row[i]", "q + row[j]"],
        "range(j + 1)": ["range(j)", "range(1, j+1)"],
        "q * mu[j][k]": ["mu[j][k]", "q * mu[k][j]", "q * mu[i][k]"],
    }
    yield reduction.projected_shortest, projection_probe, {
        "if partial and partial <= best": ["if partial < best", "if partial <= best"],
        "partial < best:": ["partial <= best:", "partial > best:"],
        "count += 1": ["count += 2", "count = 1"],
        "p + width": ["p - width", "p + width - 1", "width"],
        "cost <= best": ["cost < best", "cost == best"],
        "a - center": ["a + center", "a"],
    }
    yield geometry._polygon_counts, polygon_probe, {
        "x * t, y * t": ["x, y * t", "x * t, y", "x + t, y + t"],
        "max(axis) + 1": ["max(axis)", "max(axis) - 1"],
        'location == "interior"': ['location != "boundary"', 'location == "boundary"'],
        'location == "boundary"': ['location != "outside"', 'location == "outside"'],
    }
    yield geometry._reeve_counts, reeve_probe, {
        "x + y - t": ["x - y - t", "x + y", "x + y - t + 1", "x + y - t - 1"],
        "r * min(x, y)": ["min(x, y)", "r * max(x, y)", "r * x", "r * y"],
        "hi - lo + 1": ["hi - lo", "hi - lo - 1", "hi + lo + 1"],
        "hi - lo - 1": ["hi - lo", "hi - lo + 1", "hi - lo - 2"],
        "total - interior": ["total", "total + interior", "interior"],
    }
    yield geometry._minkowski, cube_probe, {
        "abs(det_a) * 2**n": ["abs(det_a)", "abs(det_b) * 2**n", "abs(det_a) * 2*n"],
        "abs(det_b) * 2**n": ["abs(det_b)", "abs(det_b) * 2*n", "abs(det_a) * 2**n"],
        "volume != threshold": ["volume == threshold", "volume < threshold", "True"],
        "inside += 2": ["inside += 1", "inside += 0", "inside = 2"],
        'boundary == "closed"': ['boundary == "open"', "False", "True"],
        "value < denominator": ["value <= denominator", "value > denominator", "value == denominator"],
        "prod(minima) * volume / threshold": ["volume / threshold", "prod(minima)", "volume * threshold"],
    }


def main():
    killed = Counter()
    survivors = []
    for function, probe, replacements in cases():
        if not probe(function):
            raise RuntimeError(f"baseline failed for {function.__name__}")
        source = inspect.getsource(function)
        seen = {source}
        for old, changes in replacements.items():
            if source.count(old) != 1:
                raise RuntimeError(f"ambiguous site {function.__name__} {old}")
            for new in changes:
                mutant = source.replace(old, new)
                if mutant in seen:
                    raise RuntimeError("duplicate mutant")
                seen.add(mutant)
                scope = function.__globals__.copy()
                exec(compile(mutant, "<mutant>", "exec"), scope)
                try:
                    passed = probe(scope[function.__name__])
                except ValueError:
                    passed = False
                if passed:
                    survivors.append((function.__name__, old, new))
                else:
                    killed[function.__module__] += 1
    if survivors or sum(killed.values()) < 100:
        raise RuntimeError(f"insufficient mutation coverage {killed} survivors {survivors}")
    print(f"killed {sum(killed.values())} source mutants",
          " ".join(f"{k}={v}" for k, v in sorted(killed.items())))


if __name__ == "__main__":
    main()
