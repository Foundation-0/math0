"""A latent response type specifies X, Y(0), and Y(1) jointly."""

from fractions import Fraction as F

from common import fmt, require


def decode(q):
    require(all(p >= 0 for p in q) and sum(q) == 1, "latent law")
    xy = [F(0)] * 4
    risks = [F(0)] * 2
    for u, p in enumerate(q):
        x = u >> 2
        outcomes = (u >> 1 & 1, u & 1)
        xy[2 * x + outcomes[x]] += p
        for t in (0, 1):
            risks[t] += p * outcomes[t]
    return xy, [*risks, risks[1] - risks[0]]


def limits(b, name):
    # Consistency fixes each observed part. The missing stratum contributes
    # between zero and its entire mass. Opposite choices bound the difference.
    low = [b[1], b[3]]
    high = [1 - b[0], 1 - b[2]]
    if name == "bow":
        return low[1] - high[0], high[1] - low[0]
    t = int(name[-1])
    return low[t], high[t]


def verify_twin(name, reader):
    b = [reader.rat() for _ in range(4)]
    require(all(p > 0 for p in b) and sum(b) == 1, "bow observations")
    values = []
    target = {"bow": 2, "manski0": 0, "manski1": 1}[name]
    for _ in range(2):
        xy, stats = decode([reader.rat() for _ in range(8)])
        require(xy == b, "twin marginal")
        require(stats == [reader.rat() for _ in range(3)], "twin intervention")
        values.append(stats[target])
    require(values[0] < values[1], "indistinguishable target")
    require(tuple(values) == limits(b, name), "Manski sharpness")
    require(values == [reader.rat(), reader.rat()], "endpoint claim")


def twin_records():
    observed = [F(v, 10) for v in (3, 1, 1, 5)]
    for name in ("bow", "manski0", "manski1"):
        fields = observed.copy()
        for upper in (0, 1):
            law = [F(0)] * 8
            for i, p in enumerate(observed):
                x, y = divmod(i, 2)
                missing = (upper ^ x) if name == "bow" else upper
                y0, y1 = (missing, y) if x else (y, missing)
                law[4 * x + 2 * y0 + y1] = p
            fields.extend(law)
            fields.extend(decode(law)[1])
        fields.extend(limits(observed, name))
        yield " ".join(["TWIN", name, *map(fmt, fields)])
