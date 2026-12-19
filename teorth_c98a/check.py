"""Replay the signed rectangle construction with Tiruviluamala's angular routines."""
import json
import sys
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from types import ModuleType

HERE = Path(__file__).resolve().parent
PREVIOUS = Q(1284600334185212250076625813103, 819200000000000000000000000000)
D = 1024
G = 32
W = D // G


def require(condition, message):
    if not condition:
        raise ValueError(message)


def load_kernel():
    path = HERE / "verify_c98a.py"
    source = path.read_bytes()
    require(sha256(source).hexdigest() ==
            "ef25dc3b91439a6c47fd0a6aff1c8444b424e0774da0801da4206fb888aa5d62", "kernel")
    kernel = ModuleType("tiruviluamala")
    exec(compile(source, path.name, "exec"), vars(kernel))
    # Change the spatial denominator in both charts and normalisation.
    # Even at doubled resolution the 40-bit slope keys separate all fractions.
    kernel.D = D
    kernel.SIDE = D * kernel.N
    require((2*kernel.SIDE)**2 < 1 << 40, "slope separation")
    return kernel


v = load_kernel()
PI, PI_HI = v.machin_pi_bounds()
S = v.S_SCALE
H = v.load_table(HERE / "v96_c98a_record.dat")
BASE = [(D*i, D*(i+1), D*j, D*(j+1), 100000073*h)
        for i, row in enumerate(H) for j, h in enumerate(row) if h]


def transpose(r):
    return r[2:] + r[:2]


def square(row):
    return v.sub_rect(*row[:4], G)


def partition(leaves):
    # Collapse complete sibling families, working up to the root.
    current = set()
    for node in leaves:
        require(type(node) is list and len(node) == 3 and
                all(type(z) is int for z in node), "leaf format")
        i, j, d = node
        require(d in (1, 2, 4, 8, 16, 32) and 0 <= i < d and 0 <= j < d, "dyadic cell")
        require(tuple(node) not in current, "duplicate")
        current.add(tuple(node))
    for d in (32, 16, 8, 4, 2):
        for i, j in {(x//2, y//2) for x, y, z in current if z == d}:
            children = {(2*i+a, 2*j+b, d) for a in (0, 1) for b in (0, 1)}
            parent = i, j, d//2
            require(children <= current and parent not in current, "incomplete or nested")
            current.difference_update(children)
            current.add(parent)
    require(current == {(0, 0, 1)}, "root")


def distinct(pairs):
    require(len(pairs) == len(dict(pairs)), "duplicate key")
    return dict(pairs)


def read(path):
    data = json.loads(path.read_bytes(), object_pairs_hook=distinct)
    require(set(data) == {"G", "orientation", "groups", "leaves"} and
            type(data["G"]) is int and data["G"] == G, "format")
    rows, clocks, cover = (data[k] for k in ("groups", "orientation", "leaves"))
    require(all(type(a) is list and len(a) == 107 for a in (rows, clocks, cover)), "length")
    require(all(type(t) is int and t in range(4) for t in clocks), "clock")
    require(all(type(r) is list and len(r) == 5 and all(type(x) is int for x in r)
                for r in rows), "group")
    require(v.validate_patch_structure(G, rows) == 194, "square count")
    order = json.dumps([[r[:4] for r in rows], clocks], separators=(",", ":"))
    require(sha256(order.encode()).hexdigest() ==
            "694d36b957fd475b6a94d6abda996cc9ecd25225522e543781bae4b1bd8c3911", "order")
    for leaves in cover:
        partition(leaves)
    return rows, clocks, cover


def receiving(rect, clock, leaf):
    x, r, y, t = rect
    i, j, d = leaf
    w = W // d
    l, b = x + i*w, y + j*w
    # The part with strictly greater clock value than the whole receiving box.
    later = ((x, l, y, t), (l+w, r, y, t), (x, r, y, b), (x, r, b+w, t))[clock]
    return (l, l+w, b, b+w), later


def bounds(rows, k, clock, leaves):
    past = BASE.copy()
    for rank, row in enumerate(rows):
        i, j, _, _, e = row
        base = H[i][j] * 100000073
        change = e*10**8 if rank <= k else -base
        full = base + e*10**8
        require(0 <= base + change <= full and
                base + change == (full if rank <= k else 0), "residual")
        q = square(row)
        for piece in {q, transpose(q)}:
            past.append(piece + (change,))
        if rank == k:
            height = full
    rect = square(rows[k])
    twin = transpose(rect)
    # The signed corner table depends only on the clock cutoff.
    by_strip = {}
    for leaf in leaves:
        box, hole = receiving(rect, clock, leaf)
        if twin != rect:
            i, j, d = leaf
            reflected = receiving(twin, clock ^ 2, [j, i, d])
            require(reflected == (transpose(box), transpose(hole)), "mirror clock")
        by_strip.setdefault(hole, []).append((box, leaf))
    for hole, tests in by_strip.items():
        extra = [hole] if twin == rect else [hole, transpose(hole)]
        corrections = []
        for (l, r, b, t), (x, u, y, z) in zip(extra, (rect, twin)):
            require(x <= l <= r <= u and y <= b <= t <= z, "future strip")
            if l < r and b < t:
                corrections.append((l, r, b, t, -height))
        charts = [v.corners_of_rects(v.chart_rects(past + corrections, j)) for j in range(4)]
        for box, leaf in tests:
            # Include all vertices even in a diagonal square.
            z, f = v.box_bound_int(charts, *box, diag=False)
            yield Q(3*z, (v.SIDE*v.SC*f)**2) * (S/PI)**2, k, leaf


def verify(job):
    maximum = max(bounds(*job))
    require(maximum[0] < 1, f"angular test {maximum[1:]}")
    return maximum


def main(workers):
    rows, clocks, cover = read(HERE / "certificate.json")
    require(all(3*(S*v.LAM)**2*Q(x, n*10**12) < PI**2 for n, x in v.EXT), "exterior")
    _, exterior = v.verify_exterior(PI, S)
    glob, near, peak, tail, load = v.check_line_loads(H, rows, S)
    print("Line bounds", glob, near, peak, tail, S*load)
    print("Exterior coefficient <", Q(1 + exterior*10**18//1, 10**18))
    multiplicity = [1 + (square(r) != transpose(square(r))) for r in rows]
    amount = sum(w*r[4] for w, r in zip(multiplicity, rows))
    mass = S * (v.LAM*Q(sum(map(sum, H)), 96**2*10**5) + Q(amount, (96*G)**2*10**5))
    require(amount == 9126780 and mass > Q(156811607689366, 10**14) > PREVIOUS, "gain")
    print("Excess", amount, "mass", mass, "gain", mass-PREVIOUS, flush=True)
    jobs = [(rows, k, t, cover[k]) for k, t in enumerate(clocks)]
    jobs.sort(key=lambda job: -len(job[3]))
    with ProcessPoolExecutor(max_workers=workers) as pool:
        records = list(pool.map(verify, jobs))
    require(sorted(k for v0, k, box in records) == list(range(107)), "omitted group")
    peak, k, leaf = max(records)
    print("Patch coefficient <", Q(1 + peak*10**18//1, 10**18), "group", k, "box", leaf)
    print("PASS", sum(map(len, cover)), "representatives,",
          sum(w*len(ls) for w, ls in zip(multiplicity, cover)), "with mirrors")


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 4)
