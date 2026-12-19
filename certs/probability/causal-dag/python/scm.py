"""Binary structural equations, using independent private noise per node."""

from fractions import Fraction as F
from math import prod

from common import fmt, require
from graphs import separated

# Increasing indices are topological. The least significant parent bit
# changes fastest in each local table.
GRAPHS = {
    "chain": ("XMY", (0, 1, 2)),
    "fork": ("UXY", (0, 1, 1)),
    "collider": ("XYC", (0, 0, 3)),
    "descendant": ("XYCD", (0, 0, 3, 4)),
    "simpson": ("ZXY", (0, 1, 3)),
    "mbias": ("ABXMY", (0, 0, 1, 3, 6)),
    "front": ("UXMY", (0, 1, 2, 5)),
    "napkin": ("ABWZXY", (0, 0, 3, 4, 9, 18)),
}


def states(label):
    return label.lower(), label.upper()


class Law:
    """Uppercase event letters mean one and lowercase letters mean zero."""

    def __init__(self, labels, cells):
        require(all(v >= 0 for v in cells) and sum(cells) == 1, "not a law")
        self.labels = labels
        self.cells = cells
        self.cache = {}

    def mass(self, event):
        if event not in self.cache:
            mask = value = 0
            for c in event:
                bit = 1 << self.labels.index(c.upper())
                require(not mask & bit, "duplicate event variable")
                mask |= bit
                if c.isupper():
                    value |= bit
            self.cache[event] = sum(p for i, p in enumerate(self.cells) if i & mask == value)
        return self.cache[event]

    def __call__(self, event, given=""):
        den = self.mass(given)
        require(den > 0, "undefined conditional")
        return self.mass(event + given) / den


class Model:
    def __init__(self, name, tables):
        self.labels, self.parents = GRAPHS[name]
        self.tables = tables
        require(all(0 < p < 1 for row in tables for p in row), "CPT support")
        self.obs = self.do()

    def do(self, actions=""):
        """Truncated product, including point masses for assigned nodes."""
        def factor(i, word):
            label = self.labels[i]
            value = word >> i & 1
            if label in actions.upper():
                return F(value == (label in actions))
            index = 0
            for j in reversed(range(i)):
                if self.parents[i] >> j & 1:
                    index = 2 * index + (word >> j & 1)
            p = self.tables[i][index]
            return p if value else 1 - p

        n = len(self.labels)
        return Law(self.labels, [
            prod(factor(i, word) for i in range(n)) for word in range(1 << n)
        ])

    def mask(self, nodes):
        return sum(1 << self.labels.index(v) for v in nodes)

    def check(self, left, right, given="", bar="", under="", expected=True):
        cut = self.mask(under)
        pa = [0 if v in bar else ps & ~cut
              for v, ps in zip(self.labels, self.parents, strict=True)]
        result = separated(pa, self.mask(left), self.mask(right), self.mask(given))
        require(result == expected, "graph premise")

    def descendants(self, source, skip=""):
        found = self.mask(source)
        for i, v in enumerate(self.labels):
            if v not in skip and self.parents[i] & found:
                found |= 1 << i
        return found & ~self.mask(source)

    def adjustment(self, covariates, valid):
        require(not self.descendants("X") & self.mask(covariates), "post-treatment")
        self.check("X", "Y", covariates, under="X", expected=valid)


def triple(model, name):
    p = model.obs
    common = name in ("chain", "fork")
    middle = {"chain": "M", "fork": "U", "collider": "C", "descendant": "D"}[name]
    model.check("X", "Y", expected=not common)
    model.check("X", "Y", middle, expected=common)
    out = []
    for given in ("", *states(middle)):
        residual = p("XY", given) - p("X", given) * p("Y", given)
        if bool(given) == common:
            for x in states("X"):
                for y in states("Y"):
                    require(p(x + y, given) == p(x, given) * p(y, given), "Markov CI")
        elif given == "" or given == middle:
            require(residual != 0, "missing dependence")
        out.append(residual)
    return out


def adjusted(p, x, covariate):
    return sum(p(z) * p("Y", x + z) for z in states(covariate))


def simpson(model):
    model.adjustment("", False)
    model.adjustment("Z", True)
    p = model.obs
    out = [p("Y", "X" + z) - p("Y", "x" + z) for z in ("", "z", "Z")]
    require(out[0] < 0 and min(out[1:]) > 0, "Simpson signs")
    for x in states("X"):
        estimate = adjusted(p, x, "Z")
        truth = model.do(x)("Y")
        require(estimate == truth, "back-door discrepancy")
        out.extend([estimate, truth])
    require(out[-1] - out[-3] == p("z") * out[1] + p("Z") * out[2] > 0, "causal RD")
    return out


def mbias(model):
    model.adjustment("", True)
    model.adjustment("M", False)
    p = model.obs
    out = []
    for x in states("X"):
        naive = p("Y", x)
        biased = adjusted(p, x, "M")
        truth = model.do(x)("Y")
        require(naive == truth, "empty adjustment")
        if x == "X":
            require(biased != truth, "no collider bias")
        out.extend([naive, biased, truth])
    return out


def front(model):
    # Interception plus the two back-door tests, with explicit hidden U.
    require(model.descendants("X") & model.mask("Y"), "missing causal path")
    require(not model.descendants("X", skip="M") & model.mask("Y"), "bypass")
    model.check("X", "Y", under="X", expected=False)
    model.check("M", "X", under="X")
    model.check("Y", "M", "X", under="M")
    model.check("Y", "X", "M", bar="X")
    model.check("Y", "M", "X", bar="X", under="M")
    model.check("Y", "X", "M", bar="XM")
    model.check("X", "M", bar="M")

    p = model.obs
    inner = {}
    for m in states("M"):
        dm = model.do(m)
        for x in states("X"):
            require(dm(x) == p(x), "R3 under do(m)")
            require(dm("Y", x) == p("Y", m + x), "R2 under observation")
        inner[m] = sum(p(x) * p("Y", m + x) for x in states("X"))
        require(inner[m] == dm("Y"), "mediator adjustment")
    out = list(inner.values())
    for x in states("X"):
        dx = model.do(x)
        for m in states("M"):
            dxm = model.do(x + m)
            require(dx(m) == p(m, x), "R2 mediator law")
            require(dx("Y", m + x) == dx("Y", m), "R1 insertion")
            require(dx("Y", m) == dxm("Y"), "R2 exchange")
            require(dxm("Y") == inner[m], "R3 deletion")
        risk = sum(p(m, x) * inner[m] for m in states("M"))
        require(risk == dx("Y"), "front-door discrepancy")
        require(abs(risk - p("Y", x)) > F(1, 10), "weak confounding")
        out.extend([p("Y", x), risk, dx("Y")])
    return out


def napkin(model):
    model.check("XY", "Z", "W", under="Z")
    model.check("Y", "X", "Z", bar="Z", under="X")
    model.check("Y", "Z", "X", bar="XZ")
    p = model.obs
    out = []
    for x in states("X"):
        truth = model.do(x)("Y")
        require(p("Y", x) != truth, "missing napkin confounding")
        out.extend([p("Y", x), truth])
        for z in states("Z"):
            dz = model.do(z)
            num, den = [sum(p(w) * p(event, z + w) for w in states("W"))
                        for event in (x + "Y", x)]
            require(num == dz(x + "Y") and den == dz(x) > 0, "napkin adjustment")
            require(num / den == model.do(x + z)("Y") == truth, "napkin formula")
            out.extend([num, den])
    return out


def claims(name, model):
    special = {"simpson": simpson, "mbias": mbias, "front": front, "napkin": napkin}
    if name in special:
        return special[name](model)
    return triple(model, name)


def verify_scm(name, reader):
    n = reader.number(6)
    parents = tuple(reader.number((1 << i) - 1) for i in range(n))
    require(parents == GRAPHS[name][1], "SCM graph")
    tables = [[reader.rat() for _ in range(1 << ps.bit_count())] for ps in parents]
    model = Model(name, tables)
    joint = [reader.rat() for _ in range(1 << n)]
    require(min(joint) >= 0 and sum(joint) == 1, "joint mass")
    require(joint == model.obs.cells, "factorization")
    for value in claims(name, model):
        require(reader.rat() == value, "SCM output")


def scm_records():
    for name, (_, parents) in GRAPHS.items():
        flat = iter(map(F, TABLES[name].split()))
        tables = [[next(flat) for _ in range(1 << ps.bit_count())] for ps in parents]
        require(next(flat, None) is None, "unused CPT")
        model = Model(name, tables)
        data = [p for row in tables for p in row] + model.obs.cells + claims(name, model)
        yield " ".join(["SCM", name, str(len(parents)), *map(str, parents), *map(fmt, data)])


TABLES = {
    "chain": "1/3 1/4 3/4 1/5 4/5",
    "fork": "2/5 1/6 5/6 1/5 4/5",
    "collider": "1/2 1/2 1/10 9/10 9/10 9/10",
    "descendant": "1/2 1/2 1/10 9/10 9/10 9/10 1/10 9/10",
    "simpson": "1/2 9/10 1/10 1/10 7/10 3/10 9/10",
    "mbias": "1/2 1/2 1/10 9/10 1/10 9/10 9/10 9/10 1/10 7/10 3/10 9/10",
    "front": "1/2 1/10 9/10 1/5 4/5 1/20 11/20 9/20 19/20",
    "napkin": "1/2 1/2 1/10 7/10 3/5 9/10 1/5 4/5 1/10 3/5 1/2 9/10 1/10 1/2 2/5 9/10",
}
