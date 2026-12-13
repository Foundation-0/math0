"""Produce exact signed-star and binary32 counterexamples on standard output."""

import json
from fractions import Fraction as Q
from struct import pack, unpack


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def subtract(x, y):
    return tuple(a - b for a, b in zip(x, y, strict=True))


def signed_dual():
    # Two flat triangles on opposite sides of an interior edge.
    vertices = [(-1, 0), (1, 0), (0, Q(1, 2)), (0, Q(-1, 2))]
    faces = [(0, 1, 2), (1, 0, 3)]
    edges = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3)]
    dual_area = [Q(0)] * 4
    weight = [Q(0)] * 5
    inverse_area = []
    for face in faces:
        for k in range(3):
            i, j, apex = face[k:] + face[:k]
            a = subtract(vertices[i], vertices[apex])
            b = subtract(vertices[j], vertices[apex])
            twice_area = a[0] * b[1] - a[1] * b[0]
            half_cot = Q(dot(a, b), 2 * twice_area)
            weight[edges.index(tuple(sorted((i, j))))] += half_cot
            side = subtract(a, b)
            sector = dot(side, side) * half_cot / 4
            dual_area[i] += sector
            dual_area[j] += sector
        inverse_area.append(Q(2, twice_area))

    # For u = e_01, evaluate the two quadratic terms of the symmetric form.
    down = weight[0] ** 2 * (1 / dual_area[0] + 1 / dual_area[1])
    up = sum(inverse_area)

    # Isolate the effect of W1 by setting W0 and W2 to identity.
    # d1 W1^-1 d1^T has eigenvector (1,-1) by reflection symmetry.
    circulation = [(1, -1, 0, 1, 0), (-1, 0, 1, 0, -1)]
    u = [Q(x - y, w) for x, y, w in zip(*circulation, weight, strict=True)]
    eigenvalue = dot(circulation[0], u)
    return dict(kind="signed_dual", vertices=vertices, edges=edges, faces=faces,
                W0=dual_area, W1=weight, W2=inverse_area,
                symmetric_numerator=down + up, metric_probe=u,
                metric_eigenvalue=eigenvalue, metric_numerator=eigenvalue * dot(u, u))


def f32(x):
    return unpack(">f", pack(">f", x))[0]


def eliminate(epsilon, flow):
    """Solve the two free rows of the cycle Laplacian with alpha[0] pinned."""
    e = f32(epsilon)
    a, b, c = map(f32, flow)
    p = f32(1 + e)
    r, s = f32(f32(e * a) - b), f32(b - f32(e * c))
    m = f32(-1 / p)
    q, t = f32(p + m), f32(s - f32(m * r))
    z = f32(t / q)
    y = f32(f32(r + z) / p)
    g = (y, f32(z - y), -z)
    h = tuple(f32(x) for x in subtract(flow, g))
    steps = dict(diagonal=p, rhs1=r, rhs2=s, multiplier=m, pivot=q, reduced_rhs=t,
                 alpha2=z, alpha1=y)
    trace = {k: pack(">f", v).hex() for k, v in steps.items()}
    return list(map(Q, g)), list(map(Q, h)), trace


def drift(exponent, flow):
    # Edges run 0 -> 1 -> 2 -> 0. W1 h is constant around a harmonic cycle.
    e = Q(1, 2**exponent)
    w = (e, 1, e)
    a = sum(flow) / (2 + e)
    exact_h = (a, e * a, a)
    rounded_g, rounded_h, trace = eliminate(e, flow)

    def diagnostics(g, h):
        weighted = [p * x for p, x in zip(w, h, strict=True)]
        div = [weighted[i - 1] - weighted[i] for i in range(3)]
        diff = [x * x - y * y - z * z for x, y, z in zip(flow, g, h, strict=True)]
        return dict(g=g, h=h, divergence=div, cross=dot(g, weighted),
                    h_energy=dot(h, weighted), energy_gap=dot(w, diff))

    return dict(kind="binary32", epsilon=e, flow=flow, condition=(2 + e) / e,
                exact=diagnostics(subtract(flow, exact_h), exact_h),
                binary32=diagnostics(rounded_g, rounded_h), bits=trace)


if __name__ == "__main__":
    for record in (signed_dual(), drift(23, (-5, 9, -4)), drift(22, (-5, 10, -4))):
        print(json.dumps(record, default=str, sort_keys=True, separators=(",", ":")))
