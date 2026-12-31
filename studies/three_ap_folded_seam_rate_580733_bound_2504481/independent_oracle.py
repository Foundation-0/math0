#!/usr/bin/env python3
"""Check the certificate by rational polygon integration and explicit tail updates."""

import argparse
from bisect import bisect_right
from dataclasses import dataclass
from fractions import Fraction as Q
import json
from pathlib import Path


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


HALF = Q(1, 2)
TWO_THIRDS = Q(2, 3)
BETA = Q(977, 3000)
KAPPA = -Q(227, 1500)
LOWER = -Q(11, 20)
RATE = Q(580733, 1000000)
B_UP, G_DOWN = Q(61, 50), -Q(163, 1000)
A_EDGE, B_EDGE = Q(163, 6000), Q(89, 300)
J_CAP, H_CAP = Q(3, 25), Q(117, 500)
A_CLIP, B_CLIP, TILT = -Q(3, 10), -Q(1, 4), Q(19, 10)
START, STOP, TOP = -Q(7, 500), Q(13, 500), Q(3, 500)
FOLD_WIDTH, OFFSET, RAW_OFFSET = Q(461, 1000), Q(68, 75), -Q(133, 1500)
ACTIVE, CUTOFF = Q(128, 305), Q(347, 500)
FLOOR_KINK = 1/(2*(B_UP-G_DOWN))
CAP_KINK = 1/(2*B_UP)
VOL_START, VOL_STOP = Q(2, 25), Q(3, 25)

EXPECTED_PARAMETERS = {
    "A": A_EDGE, "B": B_EDGE, "H": H_CAP, "L_0": FOLD_WIDTH,
    "a": A_CLIP, "a_prime": B_CLIP, "activation": ACTIVE,
    "b": B_UP, "beta_1": BETA, "c_0": OFFSET, "d_1": -START, "d_2": TOP,
    "g": G_DOWN, "j": J_CAP, "k": TILT, "kappa": KAPPA, "rate": RATE,
    "seam_right": STOP, "sheet_cutoff": CUTOFF, "state_max": 1, "state_min": LOWER,
    "terminal_hi": VOL_STOP, "terminal_lo": VOL_START, "x_0": RAW_OFFSET,
}


def low_state(phase):
    return 2*phase-Q(1,3)


def high_state(phase):
    return Q(8,3)-4*phase


def row_floor(state):
    if state <= FLOOR_KINK:
        return G_DOWN*state/2
    if state < CAP_KINK:
        return B_UP*state/2-Q(1,4)
    return Q(0)


def row_cap(state):
    return HALF+B_UP*min(state, CAP_KINK)/2


class Spline:
    """Local quadratics for the integral of P, with two cumulative moments."""

    def __init__(self, cells):
        breakpoints = {Q(i,1200) for i in range(-660, 504)}
        breakpoints.update((ACTIVE, FLOOR_KINK, CAP_KINK,
                            (ACTIVE-TWO_THIRDS)/B_UP, (TWO_THIRDS-ACTIVE)/(2*B_UP)))
        self.knots = sorted(breakpoints)
        require(len(cells) == len(self.knots)-1 == 1168, "oracle interval count")
        end_value = None
        self.polynomials = []
        integral = moment0 = moment1 = Q(0)
        for row, left, right in zip(cells, self.knots, self.knots[1:]):
            require(isinstance(row, list) and len(row) == 6, "oracle cell shape")
            x0, x1, y0, y1, _, _ = map(Q, row)
            require((x0, x1) == (left, right) and 0 < y0 <= y1 <= 1
                    and (end_value is None or end_value == y0), "oracle knot continuity")
            end_value = y1
            slope = (y1-y0)/(right-left)
            self.polynomials.append((integral, y0, slope/2, moment0, moment1))
            integral, moment0, moment1 = self.local(len(self.polynomials)-1, right)
        self.polynomials.append((integral, Q(1), Q(0), moment0, moment1))

    def index(self, t):
        require(LOWER <= t <= 1, "oracle spline domain")
        return bisect_right(self.knots, t)-1

    def local(self, index, t):
        x = self.knots[index]
        h = t-x
        a, b, c, m0, m1 = self.polynomials[index]
        local_mean = a*h+b*h*h/2+c*h**3/3
        return (a+b*h+c*h*h, m0+local_mean,
                m1+x*local_mean+a*h*h/2+b*h**3/3+c*h**4/4)

    def integral(self, t):
        return self.local(self.index(t), t)[0]

    def value(self, t):
        index = self.index(t)
        _, b, c, _, _ = self.polynomials[index]
        return b+2*c*(t-self.knots[index])

    def moments(self, t, derivative=False):
        value, m0, m1 = self.local(self.index(t), t)
        return (value, t*value-m0) if derivative else (m0, m1)

    def row(self, floor, cap):
        switch = min(cap, floor+HALF)
        result = (self.integral(low_state(switch))-self.integral(low_state(floor)))/2
        if switch < cap:
            result += (self.integral(high_state(switch))-self.integral(high_state(cap)))/4
        return result


def ordinary(cells, spline):
    lowest = Q(1)
    for row in cells:
        left, right, y0, y1, claim0, claim1 = map(Q, row)
        midpoint = (left+right)/2
        if left < 0:
            cap_at_middle = row_cap(midpoint)
            top_at_middle = spline.integral(low_state(cap_at_middle))/2
            tangent_slope = spline.value(low_state(cap_at_middle))*B_UP/2
        for t, y, claim in ((left, y0, claim0), (right, y1, claim1)):
            floor = row_floor(t)
            if left < 0:
                lower = top_at_middle+tangent_slope*(t-midpoint)-spline.integral(low_state(floor))/2
                require(lower <= spline.row(floor, row_cap(t)), "oracle tangent direction")
            else:
                lower = spline.row(floor, row_cap(t))
            difference = lower-RATE*y
            require(difference == claim and difference > Q(1,10**7), "oracle ordinary margin")
            lowest = min(lowest, difference)
    return lowest


@dataclass(frozen=True)
class Affine:
    dr: Q = Q(0)
    du: Q = Q(0)
    bias: Q = Q(0)

    def __call__(self, vertex):
        return self.dr*vertex[0]+self.du*vertex[1]+self.bias

    def __add__(self, other):
        if isinstance(other, Affine):
            return Affine(self.dr+other.dr, self.du+other.du, self.bias+other.bias)
        return Affine(self.dr, self.du, self.bias+other)

    __radd__ = __add__

    def __mul__(self, factor):
        return Affine(factor*self.dr, factor*self.du, factor*self.bias)

    __rmul__ = __mul__

    def __sub__(self, other):
        return self+(-1)*other

    def __rsub__(self, other):
        return -1*self+other

    def __truediv__(self, scalar):
        return self*Q(1, scalar)


def twice_area(vertices):
    return sum(x*v-y*u for (x,y), (u,v) in zip(vertices, vertices[1:]+vertices[:1]))


def slice_polygon(vertices, inequality):
    """Keep the closed half-plane where the affine expression is nonnegative."""
    result = []
    for a, b in zip(vertices, vertices[1:]+vertices[:1]):
        start, end = inequality(a), inequality(b)
        if start >= 0:
            result.append(a)
        if (start < 0 < end) or (end < 0 < start):
            fraction = start/(start-end)
            result.append(tuple(s+fraction*(t-s) for s,t in zip(a,b)))
    return tuple(result) if len(result) >= 3 and twice_area(result) > 0 else ()


def lower_choice(polygon, a, b):
    delta = b-a
    values = [delta(vertex) for vertex in polygon]
    if min(values) >= 0:
        return [(polygon,a)]
    if max(values) <= 0:
        return [(polygon,b)]
    return [(slice_polygon(polygon, delta),a), (slice_polygon(polygon, -1*delta),b)]


def upper_choice(polygon, a, b):
    return [(region,-1*chosen) for region,chosen in lower_choice(polygon,-1*a,-1*b)]


def floors(polygon, state):
    for region, first in lower_choice(polygon, B_UP*state/2-Q(1,4), Affine()):
        yield from upper_choice(region, G_DOWN*state/2, first)


def caps(polygon, state):
    return lower_choice(polygon, HALF+B_UP*state/2, Affine(bias=Q(3,4)))


def integrate(polygon, argument, spline, derivative=False):
    """Integrate along affine slices of a fan of triangles."""
    if not polygon:
        return Q(0)
    total = Q(0)
    origin = polygon[0]
    for left, right in zip(polygon[1:], polygon[2:]):
        area2 = twice_area((origin,left,right))
        if not area2:
            continue
        lo, mid, hi = sorted(argument(point) for point in (origin,left,right))
        if lo == hi:
            total += area2*(spline.value(lo) if derivative else spline.integral(lo))/2
            continue
        at_mid = spline.moments(mid, derivative)
        if lo < mid:
            at_lo = spline.moments(lo, derivative)
            total += area2*((at_mid[1]-at_lo[1])-lo*(at_mid[0]-at_lo[0]))/((mid-lo)*(hi-lo))
        if mid < hi:
            at_hi = spline.moments(hi, derivative)
            total += area2*(hi*(at_hi[0]-at_mid[0])-(at_hi[1]-at_mid[1]))/((hi-mid)*(hi-lo))
    return total


def chart_region(left, right, lower, upper):
    return ((left, lower((left,0))), (right, lower((right,0))),
            (right, upper((right,0))), (left, upper((left,0))))


def angular_integral(spline):
    require(TWO_THIRDS-4*row_floor(A_CLIP) > ACTIVE, "oracle folded high strip")
    require(TWO_THIRDS+2*Q("-.0295") > Q(".607") > ACTIVE
            and TWO_THIRDS-4*Q(".02445") > Q(".5688") > ACTIVE, "oracle low strip bounds")
    r_axis, u_axis = Affine(dr=Q(1)), Affine(du=Q(1))
    fold = FOLD_WIDTH-2*(B_UP-G_DOWN)*r_axis
    ceiling = (1+fold)/2
    raw_low = RAW_OFFSET+2*B_UP*r_axis+u_axis
    raw_high = 2*(OFFSET-2*B_UP*r_axis-u_axis)-Q(1,3)
    sheet_one = B_CLIP+TILT*u_axis
    other_high = TILT-A_CLIP-B_CLIP-2*TILT*u_axis
    low_chart = chart_region(START, STOP, Affine(), fold)
    high_chart = chart_region(START, STOP, fold, ceiling)
    rows = 0

    def row_masses(polygon, floor, state, low_fold):
        nonlocal rows
        result = Q(0)
        for subregion, cap in caps(polygon, state):
            for region, signed_state in lower_choice(subregion, state, Affine()):
                # The state sign is fixed on this polygon. Check both endpoints
                # of the strip throughout it by evaluating every vertex.
                negative = any(signed_state(point) < 0 for point in region)
                for point in region:
                    f, top = floor(point), cap(point)
                    require(f < top and LOWER <= state(point) <= 1, "oracle folded row range")
                    if negative:
                        require(f >= row_floor(state(point)) >= 0 and top <= HALF,
                                "oracle negative strip empty")
                    else:
                        hi = Q(".02445") if low_fold else Q(".044825")
                        require(Q("-.0295") <= f <= hi, "oracle strip floor")
                        require(low_state(HALF+min(0,f)) > ACTIVE
                                and high_state(HALF+max(0,f)) > ACTIVE, "oracle strip plateau")

                def mass(switch):
                    total = Q(0)
                    for tile, limit in lower_choice(region, cap, switch):
                        total += (integrate(tile, low_state(limit), spline)
                                  - integrate(tile, low_state(floor), spline))/2
                        if limit != cap:
                            total += (integrate(tile, high_state(limit), spline)
                                      - integrate(tile, high_state(cap), spline))/4
                    return total

                actual = mass(HALF+floor)
                require(actual == mass(Affine(bias=HALF)), "oracle strip integral equality")
                result += actual
                rows += 1
        return result

    low_total = Q(0)
    low_area = Q(0)
    seam_rows = 0
    for chart, sheet_zero in lower_choice(low_chart, A_CLIP+TILT*u_axis, raw_low):
        for subregion, floor0 in floors(chart, sheet_zero):
            for region, floor1 in floors(subregion, sheet_one):
                for tile, floor in upper_choice(region, floor0, floor1):
                    low_area += twice_area(tile)
                    low_total += row_masses(tile, floor, sheet_zero, True)
                    low_total += row_masses(tile, floor, sheet_one, True)
                    seam_rows += 2
    require(low_area == twice_area(low_chart), "oracle low polygon coverage")
    require(seam_rows >= 6, "oracle low strip coverage")

    high_total = Q(0)
    high_area = Q(0)
    marked_area = Q(0)
    for chart, state in lower_choice(high_chart, raw_high, other_high):
        for tile, floor in floors(chart, state):
            high_area += twice_area(tile)
            high_total += row_masses(tile, floor, state, False)
            marked = slice_polygon(tile, CUTOFF-u_axis)
            if marked:
                marked_area += twice_area(marked)
                high_total += row_masses(marked, floor, state, False)
    require(high_area == twice_area(high_chart) and marked_area ==
            twice_area(slice_polygon(high_chart, CUTOFF-u_axis)), "oracle high polygon coverage")
    return low_total, high_total, rows


def enlarged(spline, data):
    restricted_domain = chart_region(START, TOP, Affine(-2*G_DOWN, bias=J_CAP),
                                     Affine(-2*B_UP, bias=H_CAP))
    restricted = integrate(restricted_domain, Affine(du=Q(2), bias=-Q(1,3)),
                           spline, derivative=True)
    low, high, polygons = angular_integral(spline)
    terms = [
        (spline.integral(low_state(HALF+START))-spline.integral(low_state(START)))/2,
        (spline.integral(high_state(HALF+STOP))-spline.integral(high_state(Q(3,4)+START)))/4,
        restricted/RATE,
        (low+high)/(2*RATE**2),
    ]
    margin = sum(terms)-RATE
    require(margin > Q(1,10**6), "oracle enlarged margin")
    require((list(map(str,terms)), str(low), str(high), str(margin)) ==
            (data["terms"], data["low_unweighted"], data["high_weighted"], data["margin"]),
            "primitive and polygon equality")
    return margin, polygons


def ranges(data):
    vertices = (LOWER, FLOOR_KINK, CAP_KINK, Q(1))
    floors_at_vertices = [row_floor(x) for x in vertices]
    lower, upper = min(floors_at_vertices), max(floors_at_vertices)
    cap_lower = row_cap(LOWER)
    width = cap_lower-upper
    require(width > Q(1,10) and all(row_cap(x)-row_floor(x) <= Q(3,4) for x in vertices)
            and str(width) == data["ordinary_width_lower"], "oracle ordinary width")
    require(LOWER <= low_state(lower) <= low_state(HALF+upper) <= 1
            and LOWER <= high_state(Q(3,4)) <= high_state(HALF+lower) <= 1,
            "oracle ordinary state range")
    require(LOWER <= low_state(START) <= low_state(HALF+START) <= 1
            and LOWER <= high_state(Q(3,4)+TOP) <= high_state(HALF+STOP) <= 1,
            "oracle enlarged state range")
    require(upper < VOL_START < VOL_STOP < cap_lower and 3*VOL_STOP < HALF
            and 2*(VOL_STOP-VOL_START) == Q(2,25) == Q(data["terminal_defect_bound"]),
            "oracle terminal row")
    bases = [(VOL_STOP-VOL_START)*width**(depth-1) for depth in (1,2,3)]
    require(list(map(str,bases)) == data["base_volumes"]
            and all(5000*area >= RATE**depth for depth,area in enumerate(bases,1)),
            "oracle base depths")


def exponent(data):
    numerator, denominator = data["power"]
    require((numerator,denominator) == (33443,42654)
            and Q(data["benchmark"]) == Q(3629,6250)
            and RATE-Q(data["benchmark"]) == Q(93,10**6)
            and Q(data["upper_bound"]) == Q(2504481,10**6), "oracle exponent inputs")
    require(2**numerator * RATE.numerator**denominator > RATE.denominator**denominator
            and numerator * 8 * 10**12 < denominator * 2504481**2, "oracle exponent bound")
    # A shorter, differently grouped logarithm calculation also verifies
    # the two reported limiting-coefficient enclosures.
    def bracket(x):
        u = 1-2/(x+1)
        partial = Q(0)
        power = u
        for index in range(25):
            partial += power/Q(2*index+1)
            power *= u*u
        return partial, partial+power/(51*(1-u*u))

    log2_low, log2_high = bracket(Q(2))
    for rate, interval in zip((Q(3629,6250), RATE), data["enclosures"], strict=True):
        a, b = map(Q, interval)
        L, U = bracket(1/rate)
        require(0 < a < b and a*a*log2_high < 8*L <= 8*U < b*b*log2_low,
                "oracle logarithm enclosure")


def weights(length):
    return [BETA*KAPPA**i for i in range(length)]


def explicit_update(unread, sign, state):
    translate = HALF if sign == -2 else 0
    return [sign*value+translate+weight*state for value,weight in zip(unread,weights(len(unread)))]


def decode(physical):
    """Compare the compact affine state with the full vector at every step."""
    unread = list(physical)
    index, scale, bias, memory = 0, 1, Q(0), Q(0)
    state, forced = Q(1), None
    recorded, exercised = [], []
    while unread:
        remaining = len(unread)
        require(unread[0] == scale*physical[index]+bias+BETA*memory, "oracle current memory")
        if remaining == 1:
            phase = unread[0] % 1
            if VOL_START < phase < VOL_STOP:
                return recorded+[phase], exercised
            return None, exercised
        activate = remaining >= 4 and state >= ACTIVE and forced is None
        floor, cap = forced or ((START,Q(3,4)+TOP) if activate else
                                (row_floor(state),row_cap(state)))
        phase = floor+(unread[0]-floor)%1
        if not floor < phase < cap or phase == floor+HALF:
            return None, exercised
        recorded.append(phase)
        forced = None
        if activate and HALF+START < phase < HALF+STOP:
            offset = phase-HALF
            next_from_memory = scale*physical[index+1]+bias+BETA*KAPPA*memory
            require(unread[1] == next_from_memory, "oracle angular memory")
            theta = unread[1]+BETA*low_state(phase)
            phi = -2*unread[1]+HALF+BETA*high_state(phase)
            cap_angle = OFFSET-2*B_UP*offset
            angle = (cap_angle-phi)%1
            width = FOLD_WIDTH-2*(B_UP-G_DOWN)*offset
            sheet = (2*(theta-B_EDGE+2*A_EDGE+J_CAP-B_UP*offset)-angle)%2
            require(sheet in (0,1), "oracle sheet parity")
            if not 0 < angle < (1+width)/2 or angle == width or (sheet and angle >= CUTOFF):
                return None, exercised
            recorded.append(angle)
            if angle < width:
                sign = 1
                raw = RAW_OFFSET+angle+2*B_UP*offset
                states = (min(A_CLIP+TILT*angle,raw), B_CLIP+TILT*angle)
                forced = (max(row_floor(t) for t in states),row_cap(states[int(sheet)]))
                parent = low_state(phase)
            else:
                sign = -2
                raw = low_state(cap_angle-angle)
                clipped = min(TILT-A_CLIP-B_CLIP-2*TILT*angle,raw)
                forced = (row_floor(clipped),row_cap(clipped))
                parent = high_state(phase)

            translate = HALF if sign == -2 else 0
            remaining_weights = weights(remaining-2)
            parent_weights = weights(remaining-1)[1:]
            unread = [sign*v+translate+pw*parent+wt*raw
                      for v,pw,wt in zip(unread[2:],parent_weights,remaining_weights)]
            angular_inheritance = BETA*KAPPA*memory
            tail_inheritance = sign*KAPPA**2*memory
            if index and angular_inheritance and tail_inheritance:
                exercised.append([index+1,int(sheet),sign,str(angular_inheritance),str(tail_inheritance)])
            memory = sign*KAPPA**2*memory+KAPPA*parent+raw
            scale, bias = sign*scale, sign*bias+translate
            index += 2
            require(unread == [scale*v+bias+weight*memory for v,weight
                               in zip(physical[index:],remaining_weights)], "oracle seam tail memory")
            continue

        if activate and phase in (HALF+STOP,Q(3,4)+START):
            return None, exercised
        sign = 1 if phase < floor+HALF else -2
        state = low_state(phase) if sign == 1 else high_state(phase)
        if activate and phase > Q(3,4)+START:
            offset = phase-Q(3,4)
            forced = (J_CAP-2*G_DOWN*offset,H_CAP-2*B_UP*offset)
        unread = explicit_update(unread[1:],sign,state)
        memory = sign*KAPPA*memory+state
        scale, bias = sign*scale, sign*bias+(HALF if sign == -2 else 0)
        index += 1
    raise RuntimeError("missing terminal phase")


def finite_recursion():
    first, seam = Q(9,20), HALF
    initial_state = low_state(first)
    cases = []
    for angle, sign, target in ((Q(1,10),1,Q(1,5)), (Q(3,5),-2,Q(11,20))):
        for sheet in (0,1):
            theta = B_EDGE-2*A_EDGE-J_CAP+angle/2+Q(sheet,2)
            parent = low_state(seam) if sign == 1 else high_state(seam)
            raw_state = RAW_OFFSET+angle if sign == 1 else low_state(OFFSET-angle)
            next_sign = 1 if sign == 1 else -2
            target_state = low_state(target) if next_sign == 1 else high_state(target)
            translate = HALF if sign == -2 else 0
            for last in (Q(1,10),VOL_START):
                after_forced = (last-translate-BETA*target_state)/next_sign
                after_first = [
                    seam, theta-BETA*low_state(seam),
                    (target-translate-weights(2)[1]*parent-BETA*raw_state)/sign,
                    (after_forced-translate-weights(3)[2]*parent-weights(2)[1]*raw_state)/sign,
                ]
                physical = [first]+[value-weight*initial_state
                                    for value,weight in zip(after_first,weights(4))]
                phases, trace = decode(physical)
                require(trace == [[2,sheet,sign,str(BETA*KAPPA*initial_state),
                                   str(sign*KAPPA**2*initial_state)]], "oracle memory coverage")
                expected = [first,seam,angle,target,last] if last == Q(1,10) else None
                require(phases == expected, "oracle terminal recursion")
                if expected:
                    cases.extend(trace)
    return cases


def load_exact(path):
    def bad(token):
        raise ValueError(f"oracle inexact token {token}")

    def unique(pairs):
        output = dict(pairs)
        require(len(output) == len(pairs), "oracle duplicate key")
        return output

    return json.loads(path.read_bytes(), parse_float=bad, parse_constant=bad, object_pairs_hook=unique)


def run(root, probe):
    data = load_exact(root/"CERTIFICATES.json")
    require(data["parameters"] == {name:str(value) for name,value in EXPECTED_PARAMETERS.items()},
            "oracle parameters")
    if probe == "recursion":
        return finite_recursion()
    if probe == "exponent":
        exponent(data["logarithm"])
        return "exponent"
    if probe == "ranges":
        ranges(data)
        return "ranges"
    spline = Spline(data["intervals"])
    if probe == "polygon":
        margin, polygons = enlarged(spline, data["enlarged"])
        return [str(margin), polygons]
    if probe == "ordinary":
        return str(ordinary(data["intervals"], spline))
    ranges(data)
    exponent(data["logarithm"])
    minimum = ordinary(data["intervals"], spline)
    margin, polygons = enlarged(spline, data["enlarged"])
    return {
        "base_depths": 3, "cells": len(data["intervals"]), "folded_polygons": polygons,
        "ordinary_margin_floor_1e12": minimum*10**12//1,
        "enlarged_margin_floor_1e12": margin*10**12//1,
        "integer_power": data["logarithm"]["power"], "memory_traces": finite_recursion(),
        "terminal_rejections": 4,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parent)
    parser.add_argument("--probe", choices=("recursion","exponent","ranges","polygon","ordinary"))
    args = parser.parse_args()
    try:
        output = run(args.root,args.probe)
    except ValueError as error:
        if args.probe:
            print(json.dumps({"rejected":str(error)}, separators=(",",":")))
            return 42
        raise
    print(json.dumps(output, sort_keys=True, separators=(",",":")))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
