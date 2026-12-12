"""Build the public examples without importing any verifier code."""

from fractions import Fraction as Q
from itertools import product
import argparse
import json
from pathlib import Path

DATA = Path(__file__).resolve().parent / "data" / "certificates.jsonl"


def wire(value):
    if isinstance(value, Q):
        return str(value)
    if isinstance(value, dict):
        return {k: wire(v) for k, v in value.items()}
    if isinstance(value, (tuple, list)):
        return [wire(v) for v in value]
    return value


def binary(horizon, p):
    """Lexicographic paths encode every prefix as a partition label."""
    paths = list(product((0, 1), repeat=horizon))
    mass = [p ** sum(path) * (1 - p) ** path.count(0) for path in paths]
    atoms = [[i >> (horizon - t) for i in range(len(paths))] for t in range(horizon + 1)]
    return paths, mass, atoms


def tree(horizon, p, direction, special=None):
    paths, mass, atoms = binary(horizon, p)
    kind = {0: "martingale", 1: "submartingale", -1: "supermartingale"}[direction]
    initial = Q({"double": 1, "zero": 0}.get(special, 2 * horizon))
    c = Q(2**horizon) if special else initial + Q(1, 2)
    values, noise, drift, stops, maxima = [], [], [], [], []
    for i, path in enumerate(paths):
        m, a = [Q(0)], [Q(0)]
        for t, up in enumerate(path):
            if special:
                m.append(initial * (2**(t + 1) * all(path[:t + 1]) - 1))
            else:
                m.append(m[-1] + up - p)
            a.append(a[-1] + Q(direction * (1 + atoms[t][i] % 3), 6))
        x = [initial + u + v for u, v in zip(m, a)]
        maxima.append(max(x))
        stops.append(next((t for t, y in enumerate(x) if y >= c), horizon))
        values.append(x)
        noise.append(m)
        drift.append(a)
    record = dict(kind="tree", law=mass, atoms=atoms, process=list(zip(*values)),
                  relation=kind, noise=list(zip(*noise)), drift=list(zip(*drift)), level=c,
                  hit=sum((w for w, z in zip(mass, maxima) if z >= c), Q(0)),
                  max2=sum(w * z**2 for w, z in zip(mass, maxima)),
                  terminal=sum(w * x[-1] for w, x in zip(mass, values)),
                  terminal2=sum(w * x[-1]**2 for w, x in zip(mass, values)))
    if direction == 0:
        record.update(stop=stops, stopped=initial)
    return record


def azuma(horizon, d, drift):
    d, drift = Q(d), Q(drift)
    paths, mass, atoms = binary(horizon, Q(1, 2))
    walks = [[2 * sum(path[:t]) - (1 + drift) * t for t in range(horizon + 1)]
             for path in paths]
    tail = Q(sum(x[-1] >= d for x in walks), len(walks))
    x = d**2 / (2 * horizon * (1 + drift)**2)
    # First four terms of exp(x) give a rational upper bound on exp(-x).
    return dict(kind="azuma", law=mass, atoms=atoms, process=list(zip(*walks)),
                bounds=[1 + drift] * horizon, deviation=d, tail=tail,
                upper=1 / (1 + x + x**2 / 2 + x**3 / 6))


def ruin(start, barrier, steps):
    """Exhaust the stopped paths, retaining every suffix with its multiplicity."""
    upper = lower = time = 0
    for path in product((-1, 1), repeat=steps):
        x = start
        for step in path:
            if x in (0, barrier):
                break
            x += step
            time += 1
        upper += x == barrier
        lower += x == 0
    return dict(kind="ruin", start=start, barrier=barrier, steps=steps,
                hit=Q(start, barrier), duration=Q(start * (barrier - start)),
                block_tail=1 - Q(1, 2**barrier), stopped_hit=Q(upper, 2**steps),
                stopped_ruin=Q(lower, 2**steps), stopped_time=Q(time, 2**steps))


def doubling(steps):
    loss = -sum(2**i for i in range(steps))
    prob = Q(1, 2**steps)
    return dict(kind="doubling", steps=steps, loss=Q(loss), loss_prob=prob,
                win_prob=1 - prob, mean=Q(0), tail_mass=-prob * loss)


def kelly(p, bet):
    m, n = p.numerator, p.denominator
    # Locate the last dyadic grid point giving positive growth, using integers.
    scale = 2**24
    lo, hi = 0, scale
    while hi - lo > 1:
        k = (lo + hi) // 2
        if (scale + k)**m * (scale - k)**(n - m) > scale**n:
            lo = k
        else:
            hi = k
    star = p - (1 - p)
    factor = (1 + bet)**m * (1 - bet)**(n - m)
    return dict(kind="kelly", p=p, bet=bet, star=star, zero_lo=Q(lo, scale),
                zero_hi=Q(hi, scale), sign=1 if factor > 1 else -1,
                gap=(bet - star)**2 / (2 * (1 - star**2)))


def examples():
    for t in range(1, 6):
        for p in (Q(1, 2), Q(2, 3), Q(3, 5)):
            for direction in (-1, 0, 1):
                yield tree(t, p, direction)
        yield tree(t, Q(1, 2), 0, "double")
    yield tree(1, Q(1, 2), 0, "zero")
    for t in range(3, 7):
        for drift in (Q(0), Q(1, 4)):
            for d in (Q(1), Q(t, 2)):
                yield azuma(t, d, drift)
    for barrier in range(1, 10):
        for start in range(barrier + 1):
            yield ruin(start, barrier, barrier + 1)
    for steps in (1, 2, 3, 4, 8, 12, 16, 24, 32, 53, 64, 128, 256):
        yield doubling(steps)
    for p in (Q(51, 100), Q(3, 5), Q(2, 3), Q(3, 4), Q(4, 5), Q(7, 8)):
        for k in (Q(1, 4), Q(1, 2), Q(3, 4), Q(99, 100)):
            yield kelly(p, 1 - 2 * (1 - p) * k)
    for b, reward, mass in [(8, 172, Q(32829, 32768)),
                            (24, 11337728, Q(140737492379919, 140737488355328))]:
        exact = Q(1, 2**(b + 8))
        yield dict(kind="rounding", precision=b, p=(1 + exact) / (reward + 1),
                   reward=reward, exact=exact, rounded=Q(-1, 2**b),
                   mass=mass, tenths=1 + Q(1, 2**(b - 1)))
    for gain in (Q(1), Q(2, 3), Q(7, 2)):
        zero = [Q(0), Q(0)]
        fair = [zero, [-gain, gain]]
        yield dict(kind="obstruction", law=[Q(1, 2)] * 2, atoms=[[0, 0], [0, 1]],
                   process=fair, stop=[0, 1], stopped=gain / 2, noise=[zero, zero], drift=fair)


def render():
    return "".join(json.dumps(wire(r), sort_keys=True, separators=(",", ":")) + "\n"
                   for r in examples())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="replace the bundled records")
    data = render().encode("ascii")
    if parser.parse_args().write:
        DATA.write_bytes(data)
    elif data != DATA.read_bytes():
        raise SystemExit("generated records differ from data/certificates.jsonl")
    else:
        print("reproduced certificates byte for byte")
