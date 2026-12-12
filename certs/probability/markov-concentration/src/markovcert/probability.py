"""Exact certificates on finite laws, Bernoulli trials and stopped walks."""

from copy import deepcopy
from fractions import Fraction as Q
from itertools import product
from math import prod

if __name__ == "__main__":
    import sys
    from pathlib import Path

    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from markovcert.codec import read_q, require, same


def _q(x):
    require(type(x) in (int, Q), "expected an integer or Fraction")
    return Q(x)


def _vector(values, n):
    require(type(values) is list and len(values) == n, "wrong vector size")
    return [read_q(x) for x in values]


def _fields(witness, *keys):
    require(witness.keys() == set(keys), "missing or unknown claim")


def ruin(n, p):
    """Return win probabilities and mean durations at every state from 0 to n."""
    require(type(n) is int and n >= 1, "invalid upper barrier")
    p = _q(p)
    require(0 <= p <= 1, "invalid win probability")
    states = range(n + 1)
    if p == 0:
        return [Q(0)] * n + [Q(1)], [Q(k) for k in range(n)] + [Q(0)]
    if p == Q(1, 2):
        return [Q(k, n) for k in states], [Q(k * (n - k)) for k in states]
    r = (1 - p) / p
    denominator = 1 - r ** n
    wins = [(1 - r ** k) / denominator for k in states]
    return wins, [(k - n * wins[k]) / (1 - 2 * p) for k in states]


def _make_ruin(n, p):
    wins, durations = ruin(n, read_q(p))
    return dict(win=list(map(str, wins)), duration=list(map(str, durations)))


def _check_ruin(w, n, p):
    """The absorbing Dirichlet problems uniquely determine both vectors."""
    _fields(w, "win", "duration")
    up = read_q(p)
    for key, source, endpoint in (("win", 0, 1), ("duration", 1, 0)):
        v = _vector(w[key], n + 1)
        require(v[0] == 0 and v[n] == endpoint, "bad absorbing boundary")
        for k in range(1, n):
            rhs = source + up * v[k + 1] + (1 - up) * v[k - 1]
            require(v[k] == rhs, f"{key} residual at state {k}")


def _make_doubling(n):
    survival = Q(1, 2 ** n)
    loss = 1 - 2 ** n
    return dict(loss_slope="2", loss_offset="-1", continuation="1/2",
                survival=str(survival), loss=str(loss), mean=str(1 - survival + survival * loss),
                limit="1")


def _check_doubling(w, n):
    """The win state is absorbing. A loss at wealth x takes it to 2x - 1.

    The two affine coefficients give the conditional mean identity for
    every x. The survival probability halves forever, hence tends to zero.
    Finite-horizon means stay zero while the a.s. limit is the win state.
    """
    _fields(w, "loss_slope", "loss_offset", "continuation", "survival", "loss",
            "mean", "limit")
    a, b, s = (read_q(w[k]) for k in ("loss_slope", "loss_offset", "continuation"))
    win = read_q(w["limit"])
    require(s == Q(1, 2) and win == 1, "wrong coin or win state")
    require(s * a == 1 and s * b + (1 - s) * win == 0, "conditional mean changed")
    mass, wealth = Q(1), Q(0)
    for k in range(n):
        require(wealth - (a * wealth + b) == 2 ** k, "wrong stake")
        mass *= s
        wealth = a * wealth + b
    require(read_q(w["survival"]) == mass and read_q(w["loss"]) == wealth,
            "incorrect surviving branch")
    require(read_q(w["mean"]) == (1 - mass) * win + mass * wealth == 0,
            "incorrect stopped expectation")


def lll(problem, events, x):
    """Return neighbors, bad-event probability and LLL threshold per event.

    The base variables are independent fair bits. Events are falsified
    clauses (signed, nonzero variable indices) or monochromatic edges.
    Shared variables induce a valid, possibly conservative dependency graph.
    """
    require(problem in ("sat", "color"), "unknown event type")
    require(len(x) == len(events) > 0, "one witness per event required")
    x = list(map(_q, x))
    require(all(0 < a < 1 for a in x), "witness outside open unit interval")
    supports = []
    for event in events:
        require(len(event) > 0 and all(type(v) is int and v != 0 for v in event),
                "invalid variable")
        require(problem == "sat" or min(event) > 0, "negative vertex")
        support = set(map(abs, event))
        require(len(support) == len(event), "repeated variable")
        supports.append(support)
    rows = []
    for i, support in enumerate(supports):
        gamma = [j for j, other in enumerate(supports) if i != j and support & other]
        p = Q(1 if problem == "sat" else 2, 2 ** len(support))
        rows.append((gamma, p, x[i] * prod(1 - x[j] for j in gamma)))
    return rows


def _make_lll(problem, events, x):
    rows = lll(problem, events, list(map(read_q, x)))
    return dict(neighbors=[row[0] for row in rows], p=[str(row[1]) for row in rows],
                rhs=[str(row[2]) for row in rows],
                violations=[i for i, (_, p, rhs) in enumerate(rows) if p > rhs])


def _check_lll(w, problem, events, x):
    """Rebuild incidence and count bad local assignments directly."""
    _fields(w, "neighbors", "p", "rhs", "violations")
    witnesses = list(map(read_q, x))
    require(all(0 < value < 1 for value in witnesses), "bad local witness")
    n = len(events)
    ps, rhs = _vector(w["p"], n), _vector(w["rhs"], n)
    incident = {}
    for i, event in enumerate(events):
        for literal in event:
            incident.setdefault(abs(literal), set()).add(i)
    adjacency = []
    for i, event in enumerate(events):
        neighbors = set().union(*(incident[abs(v)] for v in event)) - {i}
        adjacency.append(sorted(neighbors))
        count = 0
        for bits in product((False, True), repeat=len(event)):
            if problem == "sat":
                count += all(bit == (v < 0) for bit, v in zip(bits, event))
            else:
                count += len(set(bits)) == 1
        require(ps[i] * (1 << len(event)) == count, "incorrect bad-event mass")
        threshold = witnesses[i]
        for j in neighbors:
            threshold -= threshold * witnesses[j]
        require(rhs[i] == threshold, "incorrect LLL threshold")
    require(same(w["neighbors"], adjacency), "incorrect dependency graph")
    failed = [i for i in range(n) if ps[i] > rhs[i]]
    require(same(w["violations"], failed), "wrong LLL verdict")


def moments(values, weights):
    """Return the mean, second raw moment and variance of a finite law."""
    require(len(values) == len(weights) > 0, "bad finite support")
    xs, ps = list(map(_q, values)), list(map(_q, weights))
    require(min(ps) >= 0 and sum(ps) == 1, "invalid probability mass")
    mean = sum(x * p for x, p in zip(xs, ps))
    second = sum(x * x * p for x, p in zip(xs, ps))
    return mean, second, second - mean ** 2


def concentration(values, weights, level, t, theta):
    """Return (event mass, bound) pairs on a nonnegative law with positive mean.

    The Paley-Zygmund pair is a lower bound. The other three are upper
    bounds. All events include equality at the specified threshold.
    """
    mu, second, var = moments(values, weights)
    require(min(values) >= 0 and second > 0, "need nonnegative, nonzero law")
    level, t, theta = map(_q, (level, t, theta))
    require(level > 0 and t > 0 and 0 <= theta < 1, "invalid threshold")

    def mass(predicate):
        return sum((p for x, p in zip(values, weights) if predicate(x)), Q(0))

    return {
        "markov": (mass(lambda x: x >= level), mu / level),
        "chebyshev": (mass(lambda x: abs(x - mu) >= t), var / t ** 2),
        "cantelli": (mass(lambda x: x - mu >= t), var / (var + t ** 2)),
        "paley_zygmund": (mass(lambda x: x >= theta * mu), (1 - theta) ** 2 * mu ** 2 / second),
    }


def _make_moments(values, weights, level, t, theta, forged_variance=None):
    xs, ps = list(map(read_q, values)), list(map(read_q, weights))
    mu, second, var = moments(xs, ps)
    claims = concentration(xs, ps, read_q(level), read_q(t), read_q(theta))
    w = dict(mean=str(mu), second=str(second), variance=str(var))
    w.update({k: list(map(str, pair)) for k, pair in claims.items()})
    if forged_variance is not None:
        fake = read_q(forged_variance)
        w["forged_bound"] = str(fake / (fake + read_q(t) ** 2))
    return w


def _check_moments(w, values, weights, level, t, theta, forged_variance=None):
    keys = ["mean", "second", "variance", "markov", "chebyshev", "cantelli", "paley_zygmund"]
    if forged_variance is not None:
        keys.append("forged_bound")
    _fields(w, *keys)
    xs, ps = list(map(read_q, values)), list(map(read_q, weights))
    a, t, theta = map(read_q, (level, t, theta))
    require(a > 0 and t > 0 and 0 <= theta < 1, "inadmissible threshold")
    require(min(xs) >= 0 and min(ps) >= 0 and sum(ps) == 1, "invalid law")
    mu, second, var = (read_q(w[k]) for k in ("mean", "second", "variance"))
    atoms = list(zip(xs, ps))
    require(sum((x - mu) * p for x, p in atoms) == 0, "incorrect mean")
    require(var == sum((x - mu) ** 2 * p for x, p in atoms), "incorrect variance")
    require(second == var + mu * mu > 0, "incorrect second moment")
    for key, excluded, numerator, denominator in (
        ("markov", lambda x: x < a, mu, a),
        ("chebyshev", lambda x: mu - t < x < mu + t, var, t * t),
        ("cantelli", lambda x: x < mu + t, var, var + t * t),
        ("paley_zygmund", lambda x: x < theta * mu, (mu - theta * mu) ** 2, second),
    ):
        mass, bound = _vector(w[key], 2)
        require(mass + sum(p for x, p in atoms if excluded(x)) == 1, f"bad {key} event")
        require(bound * denominator == numerator, f"bad {key} bound")
        require(mass >= bound if key == "paley_zygmund" else mass <= bound, f"{key} failed")
    if forged_variance is not None:
        fake, bound = read_q(forged_variance), read_q(w["forged_bound"])
        require(0 <= fake < var and bound * (fake + t * t) == fake, "wrong forged bound")
        require(bound < read_q(w["cantelli"][0]), "forgery does not contradict the tail")


def exp_upper(x, degree):
    """Upper bound exp(-x) by the reciprocal of a positive Taylor sum."""
    x = _q(x)
    require(x >= 0 and type(degree) is int and degree >= 0, "invalid Taylor parameters")
    term = total = Q(1)
    for i in range(1, degree + 1):
        term *= x / i
        total += term
    return 1 / total


def _check_upper(pair, x, degree, mass):
    exponent, bound = _vector(pair, 2)
    require(exponent == x >= 0, "incorrect exponent")
    polynomial = Q(1)
    for i in range(degree, 0, -1):
        polynomial = 1 + polynomial * x / i
    require(bound * polynomial == 1 and mass <= bound, "wrong Taylor bound")


def _make_azuma(steps, t, degree):
    """Use smaller stakes after crossing zero. Each branch is equiprobable."""
    levels = [[Q(0)]]
    for cap in map(read_q, steps):
        nxt = []
        for parent in levels[-1]:
            stake = cap if parent <= 0 else cap / 2
            nxt.extend([parent - stake, parent + stake])
        levels.append(nxt)
    t = read_q(t)
    tail = Q(sum(x >= t for x in levels[-1]), len(levels[-1]))
    x = t ** 2 / (2 * sum(read_q(c) ** 2 for c in steps))
    return dict(tree=[list(map(str, row)) for row in levels], tail=str(tail),
                azuma=[str(x), str(exp_upper(x, degree))])


def _check_azuma(w, steps, t, degree):
    _fields(w, "tree", "tail", "azuma")
    tree = w["tree"]
    require(type(tree) is list and len(tree) == len(steps) + 1, "bad tree height")
    parents = _vector(tree[0], 1)
    require(parents == [0], "nonzero initial wealth")
    variance_proxy = Q(0)
    for i, step in enumerate(steps):
        cap = read_q(step)
        children = _vector(tree[i + 1], 2 * len(parents))
        for j, parent in enumerate(parents):
            lo, hi = children[2 * j:2 * j + 2]
            require(lo + hi == 2 * parent, "conditional mean residual")
            require(0 < hi - parent <= cap, "increment bound violated")
            require((hi - parent) * (2 if parent > 0 else 1) == cap, "wrong adaptive stake")
        variance_proxy += cap * cap
        parents = children
    threshold, mass = read_q(t), read_q(w["tail"])
    require(threshold > 0 and mass * (1 << len(steps)) == sum(y >= threshold for y in parents),
            "wrong Azuma tail")
    _check_upper(w["azuma"], threshold ** 2 / (2 * variance_proxy), degree, mass)


def _make_independent(p, t, degree):
    """Upper tails of the centered sum of independent Bernoulli variables."""
    ps = list(map(read_q, p))
    law = [Q(1)]
    for prob in ps:
        updated = [Q(0)] * (len(law) + 1)
        for k, mass in enumerate(law):
            updated[k] += mass * (1 - prob)
            updated[k + 1] += mass * prob
        law = updated
    variance = sum(a * (1 - a) for a in ps)
    radius = max(max(ps), 1 - min(ps))
    t = read_q(t)
    tail = sum(m for k, m in enumerate(law) if k >= sum(ps) + t)
    h = 2 * t ** 2 / len(ps)
    b = t ** 2 / (2 * (variance + radius * t / 3))
    return dict(law=list(map(str, law)), tail=str(tail), variance=str(variance),
                radius=str(radius), hoeffding=[str(h), str(exp_upper(h, degree))],
                bernstein=[str(b), str(exp_upper(b, degree))])


def _check_independent(w, p, t, degree):
    _fields(w, "law", "tail", "variance", "radius", "hoeffding", "bernstein")
    ps, t = list(map(read_q, p)), read_q(t)
    require(all(0 < a < 1 for a in ps) and t > 0, "bad independent trial")
    n = len(ps)
    law = [Q(0)] * (n + 1)
    for bits in product((0, 1), repeat=n):
        law[sum(bits)] += prod(a if b else 1 - a for a, b in zip(ps, bits))
    require(law == _vector(w["law"], n + 1) and sum(law) == 1, "bad sum distribution")
    mu = sum(k * m for k, m in enumerate(law))
    variance = sum((k - mu) ** 2 * m for k, m in enumerate(law))
    radius = max(abs(bit - a) for bit in (0, 1) for a in ps)
    require(variance == read_q(w["variance"]) and radius == read_q(w["radius"]),
            "bad Bernstein parameters")
    mass = read_q(w["tail"])
    require(mass == sum(m for k, m in enumerate(law) if k - mu >= t), "incorrect sum tail")
    _check_upper(w["hoeffding"], 2 * t * t / n, degree, mass)
    _check_upper(w["bernstein"], 3 * t * t / (6 * variance + 2 * radius * t), degree, mass)


_TIGHT = dict(values=["0", "3"], weights=["2/3", "1/3"], level="3", t="2", theta="1/2")
CASES = {
    "ruin-fair": dict(n=10, p="1/2"),
    "ruin-biased": dict(n=8, p="3/5"),
    "ruin-rare": dict(n=16, p="1/100"),
    "doubling-stop": dict(n=64),
    "lll-sat-symmetric": dict(problem="sat", x=["1/3"] * 4,
                              events=[[1, -2, 3], [-3, 4, 5], [-5, 6, 7], [-7, 8, 9]]),
    "lll-sat-asymmetric": dict(problem="sat", x=["1/3", "1/5", "1/5", "1/5"],
                               events=[[1, 2, 3], [-1, 4, 5], [-2, 6, 7], [-3, 8, 9]]),
    "lll-sat-failure": dict(problem="sat", x=["1/4"] * 4,
                            events=[[1, 2], [-1, 2], [1, -2], [-1, -2]]),
    "lll-color-symmetric": dict(problem="color", x=["1/3"] * 3,
                                events=[[1, 2, 3, 4], [4, 5, 6, 7], [7, 8, 9, 10]]),
    "lll-color-asymmetric": dict(problem="color", x=["1/3", "1/5", "1/5", "1/5"],
                                 events=[[1, 2, 3, 4], [1, 5, 6, 7],
                                         [2, 8, 9, 10], [3, 11, 12, 13]]),
    "lll-color-failure": dict(problem="color", x=["1/3"] * 3,
                              events=[[1, 2], [2, 3], [3, 1]]),
    "moments-tight": _TIGHT,
    "moments-general": dict(values=["0", "1", "2", "5"], weights=["1/8", "1/2", "1/4", "1/8"],
                            level="3", t="2", theta="2/3"),
    "moments-forged": dict(**_TIGHT, forged_variance="1"),
    "azuma-adaptive": dict(steps=["1", "2", "1", "2", "1", "2"], t="4", degree=8),
    "independent-coins": dict(p=["1/4", "3/4", "1/3", "2/3", "1/2", "1/2"], t="2", degree=8),
}

_METHODS = {
    "ruin": (_make_ruin, _check_ruin),
    "doubling": (_make_doubling, _check_doubling),
    "lll": (_make_lll, _check_lll),
    "moments": (_make_moments, _check_moments),
    "azuma": (_make_azuma, _check_azuma),
    "independent": (_make_independent, _check_independent),
}


def records():
    """Build a fresh record for each fixed input."""
    result = []
    for name, inputs in CASES.items():
        params = deepcopy(inputs)
        kind = name.partition("-")[0]
        make, _ = _METHODS[kind]
        result.append(dict(id=name, kind=kind, **params, **make(**params)))
    return result


def verify(record):
    """Bind all inputs to the selected example, then check the supplied claims."""
    require(type(record) is dict and type(record.get("id")) is str
            and record["id"] in CASES, "unknown probability example")
    name = record["id"]
    kind = name.partition("-")[0]
    params = CASES[name]
    require(record.get("kind") == kind, "wrong probability kind")
    require(all(same(record.get(k), v) for k, v in params.items()), "wrong input")
    claims = {k: v for k, v in record.items() if k not in params and k not in ("id", "kind")}
    _, check = _METHODS[kind]
    check(claims, **params)


if __name__ == "__main__":
    for item in records():
        verify(item)
