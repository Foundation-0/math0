"""Verify the three weighted projections on the entire rational edge space."""

import json
from fractions import Fraction as Q
from pathlib import Path


class Invalid(ValueError):
    pass


def require(predicate, message):
    if not predicate:
        raise Invalid(message)


def parse(values, count):
    require(type(values) is list and len(values) == count, "potential length")
    out = list(map(Q, values))
    require(list(map(str, out)) == values, "noncanonical potential")
    return out


class Projectors:
    """Build columns by scattering each face potential around its boundary."""

    def __init__(self, mesh, star):
        self.edges = mesh["edges"]
        self.n = mesh["vertices"]
        self.w = list(map(Q, star["weights"][1]))
        self.triangles = []
        for a, b, c in mesh["faces"]:
            terms = []
            for i, j in ((a, b), (b, c), (c, a)):
                k = self.edges.index(sorted((i, j)))
                terms.append((k, 1 if self.edges[k][0] == i else -1))
            self.triangles.append(terms)

    def column(self, j, alpha, beta):
        gradient = [alpha[b] - alpha[a] for a, b in self.edges]
        circulation = [Q(0)] * len(self.edges)
        for value, boundary in zip(beta, self.triangles, strict=True):
            for i, sign in boundary:
                circulation[i] += sign * value
        coexact = [value / w for value, w in zip(circulation, self.w, strict=True)]
        h = [int(i == j) - gradient[i] - coexact[i] for i in range(len(self.edges))]
        balance = [Q(0)] * self.n
        for (a, b), weight, x in zip(self.edges, self.w, h, strict=True):
            balance[a] -= weight * x
            balance[b] += weight * x
        require(not any(balance), "harmonic divergence")
        for boundary in self.triangles:
            require(sum(sign * h[i] for i, sign in boundary) == 0, "harmonic curl")
        return gradient, coexact, h

    def check(self, record, star, betti):
        columns = record["columns"]
        m = len(self.edges)
        require(len(columns) == m, "incomplete basis")
        images = []
        killed = 0
        for j, (a, b) in enumerate(columns):
            alpha = parse(a, self.n)
            beta = parse(b, len(self.triangles))
            images.append(self.column(j, alpha, beta))
            # Changing one potential coordinate must upset the normal equations.
            for v in (alpha, beta):
                if v:
                    v[0] += 1
                    try:
                        self.column(j, alpha, beta)
                    except Invalid:
                        killed += 1
                    else:
                        raise Invalid("accepted corrupt basis potential")
                    v[0] -= 1

        dims = self.n - betti[0], m - self.n + betti[0] - betti[1], betti[1]
        for name, matrix, dim in zip(("gradient", "coexact", "h"), zip(*images), dims, strict=True):
            require(sum(col[j] for j, col in enumerate(matrix)) == dim, "projector trace")
            for j, col in enumerate(matrix):
                for i in range(j):
                    require(self.w[i] * col[i] == self.w[j] * matrix[i][j], "weighted symmetry")
            for flow in star["flows"]:
                x = list(map(Q, flow["omega"]))
                y = [sum(a * b for a, b in zip(row, x, strict=True)) for row in zip(*matrix)]
                require(list(map(str, y)) == flow[name], "projection of stored flow")
        return killed


def read(file):
    path = Path(__file__).with_name("data") / file
    return list(map(json.loads, path.read_text(encoding="ascii").splitlines()))


def main():
    meshes = read("complexes.jsonl")
    records = read("basis.jsonl")
    require(len(meshes) == 11 and len(records) == 2 * len(meshes), "inventory")
    total = rejected = 0
    for k, cert in enumerate(records):
        mesh, index = meshes[k // 2], k % 2
        require(set(cert) == {"name", "star", "columns"} and cert["name"] == mesh["name"]
                and type(cert["star"]) is int and cert["star"] == index, "basis header")
        star = mesh["stars"][index]
        check = Projectors(mesh, star)
        rejected += check.check(cert, star, mesh["betti"])
        total += len(check.edges)
    print(f"{3 * len(records)} projectors verified on {total} basis inputs, {rejected} mutations rejected")


if __name__ == "__main__":
    main()
