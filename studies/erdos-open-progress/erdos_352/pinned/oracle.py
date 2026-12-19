"""Standalone exact scalar cross-check for #352.

Verifies finite inequalities and exponents. This program is not a check
of measurability, Fourier identities or the analytic reductions.
"""
import argparse
import json
from copy import deepcopy
from fractions import Fraction as Q
from itertools import product
from math import comb
from pathlib import Path


class Invalid(ValueError):
    pass


def require(test, label):
    if not test:
        raise Invalid(label)


def forbid(literal):
    raise Invalid(f"nonintegral literal {literal}")


def unpack(fields):
    require(len(dict(fields)) == len(fields), "duplicate keys")
    return dict(fields)


def shape(c):
    fields = """determinant neighbors weight_den weight_sum cutoff_mass chi_bits
    smooth_bits kernel_bits shift_bits empty_factor tile_sum low_bits coarse_den
    linear_bits mixed_bits gap_order kernel_osc_bits horizontal_bits vertical_bits
    global_L2_bits moment_degree term_choices coefficient atom_bound cutoffs
    local_symbol_bits high_bits sum_den series_factor pair_bits threshold_bits
    disk_radius_fourth_num disk_radius_fourth_den lattice_radius_den""".split()
    require(type(c) is dict and set(c) == set(fields), "schema")
    for key in fields:
        values = c[key] if key == "neighbors" else [c[key]]
        require(type(values) is list and
                all(type(x) is int and 0 <= x <= 4096 for x in values), key)


def geometry(c):
    # Adjacent or identical parents. Enumerate bits in the two children.
    offsets = {2 * j + b - a for j, a, b in product(range(2), repeat=3)}
    require(sorted(k for k in offsets if k >= 2) == c["neighbors"], "cover")
    require(c["determinant"] * Q(1, 2) == 1, "area normalization")
    # The coefficient rows for the two ordinates in slope/intercept
    # variables are (u,1), (v,1). Put v=u+d. For the third point, split
    # the second vector along the chord and a vertical vector (0,1/d).
    # The shear matrix [1,0;m,1] has determinant polynomial 1+0*m.
    a, b, slope, e = (1, 0), (0, 0), (0, 1), (1, 0)
    def product_coefficients(x, y):
        return x[0]*y[0], x[0]*y[1]+x[1]*y[0], x[1]*y[1]
    col = tuple(x-y for x, y in zip(product_coefficients(a, e),
                                     product_coefficients(b, slope)))
    require(col == (1, 0, 0), 'shear unimodular')
    require((1 + (-1), 0 + 0) == (0, 0), 'gap and inverse gap powers')
    # Powers of lambda and h in amplitude squared and the two Jacobians.
    powers = ((2, -2), (-1, 0), (-1, 1))
    require(tuple(map(sum, zip(*powers))) == (0, -1), "energy scaling")
    require(c["disk_radius_fourth_den"] > 0, "disk denominator")
    radius4 = Q(c["disk_radius_fourth_num"], c["disk_radius_fourth_den"])
    require(Q(3, 4) ** 2 * 3 * radius4 == 1, "equilateral endpoint")
    require(c["lattice_radius_den"] > 0, "lattice denominator")
    diameter_error = Q(2, c["lattice_radius_den"])
    require(diameter_error < 1, "disjoint lattice disks")
    require(c["lattice_radius_den"] ** 2 == 9, "reciprocal disk area factor")
    perturb = Q(1, 2) * diameter_error ** 2
    require(perturb == Q(2, 9) < 1, "repeated center")
    require(diameter_error + perturb == Q(8, 9), "positive diameter")
    require(2 * diameter_error + diameter_error ** 2 < 2, "D >= 1")


def one_pin():
    # The supplementary determinant-density note. Signed determinant at
    # a fixed vertex. Polar substitution s=t/r contributes exponents
    # |t|^(-1/2) r to the 3/2 power of the dual kernel times |ds|.
    require(Q(3, 2) * (1-2) + 1 == Q(-1, 2), "dual kernel t")
    require(Q(3, 2) * 2 - 2 == 1, "dual kernel r")
    require(Q(2, 3) * Q(-1, 2) == Q(-1, 3), "Holder time exponent")
    require(3 * 2 * 1 <= 2 ** 3, "ordered triples")
    require(2 * Q(4, 3) + 1 - Q(2, 3) == 3, "density L2 power")
    require(2 * 2 ** 2 / (1 - Q(2, 3)) + 2 == 26, "density L2 factor")
    sector = Q(1, 4)
    require(sector * Q(2 ** 2 - 1, 2) == Q(3, 8), "sector mass")
    require(4 * sector <= 1 and 10 - sector > 2, "sector pair")
    require(2 + 2 * 10 == 22 < 100, "ball pair")


def smooth(c, cap):
    # Expand s^4 (1-s)^4 and differentiate its coefficient list.
    mass = c["cutoff_mass"]
    poly = [0] * 4 + [(-1) ** i * comb(4, i) * mass for i in range(5)]
    require(sum(Q(a, i + 1) for i, a in enumerate(poly)) == 1, "cutoff integral")
    for k in range(1, 5):
        require(poly[0] == sum(poly) == 0, f"gluing order {k}")
        require(sum(map(abs, poly)) <= cap["chi"], "derivative bound")
        poly = [i * a for i, a in enumerate(poly)][1:]
    require(mass * 16 * 8 ** 3 < cap["chi"], "coefficient majorant")
    require(8 ** 2 * cap["chi"] <= cap["smooth"], "transition dilation")
    require(4 * 8 * (2 + 4) * cap["chi"] < 2 ** 48, "kernel derivatives")
    require(4 * 2 ** 48 <= cap["kernel"], "kernel decay")
    require(5 * 3 ** 2 * 2 * cap["kernel"] <= cap["shift"], "shift and derivative")
    require(max(4 ** 2, 2 ** 2) <= c["empty_factor"] ** 2, "zero line")
    require(4 * cap["shift"] ** 2 * c["empty_factor"] ** 2 <= cap["low"],
            "low integral")
    require((2 + 2 * 5 ** 2) ** 2 <= 2 ** 12, "kernel on unit tile")
    mixed = 2 * cap["shift"] * 2 ** 12 * cap["linear"] * c["empty_factor"]
    require(2 * mixed ** 2 <= cap["mixed"] ** 2, "mixed integral")


def oscillation(c, cap):
    h = Q(1, 4)
    ds = [r + v - u for r in c["neighbors"]
          for u, v in product((-h, 1 + h), repeat=2)]
    dmin, dmax = min(ds), max(ds)
    require(Q(1, 2) <= dmin and dmax <= 5, "gap")
    order = c["gap_order"]
    require(order >= 8, "gap order")
    # Extremes for real p in [-order,1].
    amplitude = max(dmin ** (-order), dmax, 1)
    require(amplitude <= 2 ** 8, "oscillatory amplitude")
    # Twice differentiating the reciprocal phase gives coefficient 2.
    # The mean-value bound on the difference contributes a factor 3.
    curvature = Q(2 * 3, 5 ** 4)
    require(curvature >= Q(1, 2 ** 8), "curvature")
    vdc = 2 + 2 * Q(1, 3)       # pi > 3
    require(vdc <= 4, "van der Corput")
    require((4 * amplitude ** 2) ** 2 * (2 ** 8) <= cap["kernel_osc"] ** 2,
            "kernel Fourier bound")
    rho_power = Q(-1, 3)
    require(-(1 + rho_power) / 2 == rho_power, "oscillation balance")
    require(2 * amplitude ** 2 + cap["kernel_osc"] <= cap["horizontal"] ** 2,
            "horizontal squaring")
    # D=|lambda|^2 |eta| / |xi|^2. Minimize over the allowed bands.
    intensity = h / 4 ** 2
    require(intensity == Q(1, 64), "normalized intensity")
    require(cap["vertical"] ** 6 * intensity >=
            (cap["horizontal"] * 2) ** 6, "vertical rescaling")
    require(Q(1, 2) + rho_power / 2 == Q(1, 3), "vertical exponent")
    require(h - Q(4, 32) >= Q(1, 8), "separated vertical supports")
    # Integral of |s|^(-2/3) over [-8,8] from 8^(1/3)=2.
    require(2 ** 3 == 8, "cubic")
    comparable = 2 * 2 * 3 * 32
    separated = 2 ** 2 * 8
    require(max(comparable, separated) <= 2 ** 10, "final convolution")
    require(cap["vertical"] * 2 ** 5 <= cap["global_L2"], "global L2")
    require(Q(1, 3) + Q(1, 2) == Q(5, 6), "global exponent")



def moment_statistics(linear):
    """Enumerate absolute Leibniz majorants for moments in the line variable.

    X=xi/N, Y=eta/M, x=1/X, y=1/Y, w=T(v-v_k), T=N/M. Ignore
    scalar factors 1/N, 1/M, 1/T and signs. The four differential
    directions are da, dxi, db/T, deta+v_k db. An atom image's value
    lists the factors replacing that atom on differentiation. A blank
    string is a bounded scalar. No key means a zero derivative.
    """
    images = [
        {"u": "x"},
        {"u": "ux", "X": "", "x": "xx"},
        {"v": "y", "w": "y"},
        {"v": "wy", "w": "wy", "Y": "", "y": "yy"},
    ]
    # The derivative of v-u in each direction is its indicated slope
    # derivative with a common 1/N. Multiplication by the numerator
    # of the phase then introduces either X or Y/T, up to signs.
    numerators = "X" if linear else "XY"
    variables = "uX" if linear else "uXvYw"
    initial = (int(not linear), "", (0,) * len(variables))
    orders = [(), (0, 0), (1, 1)]
    more = [()] if linear else [(), (2, 2), (3, 3)]
    branch = scalar = growth = depth = gap = 0
    for left, right in product(orders, more):
        states = {initial}
        for direction in left + right:
            table = images[direction]
            slope = table["u" if direction < 2 else "v"]
            following = set()
            for p, atoms, cuts in states:
                # Each child = gap power, factors, new cutoff orders,
                # upper bound on the new scalar. Use 2 pi < 8.
                children = []
                for pos, a in enumerate(atoms):
                    if a in table:
                        new = atoms[:pos] + table[a] + atoms[pos + 1:]
                        children.append((p, new, cuts, 1))
                for pos, a in enumerate(variables):
                    if a in table:
                        counts = list(cuts)
                        counts[pos] += 1
                        children.append((p, atoms + table[a], tuple(counts), 1))
                if p:
                    children.append((p - 1, atoms + slope, cuts, abs(p)))
                for n in numerators:
                    children.append((p - 2, atoms + n + slope, cuts, 8))
                if direction in (1, 3):
                    children.append((p - 1, atoms, cuts, 8))
                # Differentiate the output exponential. Its coordinates
                # on the translated unit tile are bounded by one. In
                # direction four expand v_k=v-w/T to remove k.
                for term in (("", "v", "w") if direction == 3 else ("",)):
                    children.append((p, atoms + term, cuts, 8))
                branch = max(branch, len(children))
                for power, factors, orders2, coeff in children:
                    following.add((power, "".join(sorted(factors)), orders2))
                    scalar = max(scalar, coeff)
                    growth = max(growth, len(factors) - len(atoms))
                    depth = max(depth, max(orders2))
                    gap = max(gap, -power)
            states = following
    return branch, scalar, growth, depth, gap


MOMENTS = [moment_statistics(linear) for linear in (False, True)]


def localization(c, cap):
    for branch, factor, growth, depth, gap in MOMENTS:
        require(branch <= c["term_choices"], "enumerated branch")
        require(factor <= c["coefficient"], "enumerated factor")
        require(growth <= 3 and depth <= 2, "enumerated degree")
        require(gap <= c["gap_order"], "enumerated gap")
    m = c["moment_degree"]
    require(m == 2, "quadratic moments")
    require(c["cutoffs"] >= 5, "cutoff count")
    # Each derivative adds at most three monomial factors. The isolated
    # gap power decreases by at most two per derivative. Count possible
    # factors before the last derivative including the cutoffs, one gap
    # power, the output exponential and the phase.
    d = 2 * m
    require(1 - 2 * d >= -c["gap_order"], "differentiated gap")
    require(3 * (d - 1) <= c["coefficient"] and
            max(8, c["gap_order"]) <= c["coefficient"], "coefficient")
    require((3 * (d - 1) + c["cutoffs"] + 3) * 8 <= c["term_choices"],
            "Leibniz choices")
    require(c["atom_bound"] >= max(8, Q(17, 4), 4, 2), "atom size")
    B = c["term_choices"] * c["coefficient"] * c["atom_bound"] ** 3
    require(9 * B ** d * cap["smooth"] ** c["cutoffs"] <= cap["local_symbol"],
            "localized multiplier")
    require(2 + 4 <= 8 and 8 ** 2 <= c["tile_sum"], "sheared tile sum")
    linear = 3 * B ** m * cap["smooth"] ** 2 * 2 ** c["gap_order"]
    require(linear ** 2 * c["tile_sum"] <= cap["linear"] ** 2, "linear symbol")
    # Square to remove sqrt(5) from angular overlap. The factor two
    # comes from the two projection norms sqrt(2/N) and sqrt(2/M).
    require(5 * (cap["local_symbol"] * cap["global_L2"] * c["tile_sum"] * 2) ** 2
            <= cap["high"] ** 2, "localized L1")
    large = Q(1, 2) - Q(1, 2)
    small = Q(5, 6) - Q(1, 2) - Q(1, 2)
    require((large, small) == (0, Q(-1, 6)), "L1 powers")


def summation(c, cap):
    den, split, series = c["weight_den"], c["coarse_den"], c["sum_den"]
    require(min(den, split, series) > 0, "series exponents")
    power_loss = Q(1, 2 * den)
    require(Q(1, 2) - Q(2, split) - power_loss >= Q(1, series), "mixed decay")
    require((Q(1, 6) - power_loss) / split - power_loss >= Q(1, series),
            "high decay")
    # Test (1-2^(-1/n))^(-1) < k without evaluating the root.
    for n, k in [(den, Q(c["weight_sum"], 2)), (series, Q(c["series_factor"]))]:
        require(k > 1 and k ** n < 2 * (k - 1) ** n, "geometric series")
    L = c["series_factor"]
    # Two orientations and a factor two per band. Sum n q^n <= L^2.
    need = cap["low"] + 4 * L * cap["mixed"] + 8 * L ** 2 * cap["high"]
    require(need <= cap["pair"], "summed normalized pair bound")
    count = len(c["neighbors"])
    cost = 2 * count * c["determinant"] * c["weight_sum"]
    require(cost <= 2400, "global constant")
    require(2400 * cap["pair"] < cap["threshold"], "strict threshold")


def verify(c):
    shape(c)
    powers = {k[:-5]: 1 << a for k, a in c.items() if k.endswith("_bits")}
    geometry(c)
    one_pin()
    for block in (smooth, oscillation, localization, summation):
        block(c, powers)


def run(path):
    data = json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unpack,
                      parse_float=forbid, parse_constant=forbid)
    verify(data)
    rejected = 0
    for key, value in data.items():
        for index in range(len(value) if isinstance(value, list) else 1):
            copy = deepcopy(data)
            if isinstance(value, list):
                copy[key][index] = 0
            else:
                copy[key] = 0
            try:
                verify(copy)
            except Invalid:
                rejected += 1
            else:
                raise Invalid(f"negative control survived: {key} [{index}]")
    require(rejected >= 25, "insufficient mutations")
    print(f"PASS arithmetic oracle | threshold 2^{data['threshold_bits']} | "
          f"zero mutations rejected {rejected}/{rejected}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("bounds", nargs="?", type=Path,
                        default=Path(__file__).resolve().parents[1] / "bounds.json")
    try:
        run(parser.parse_args().bounds)
    except (ValueError, OSError) as problem:
        raise SystemExit(f"FAIL {problem}") from None
