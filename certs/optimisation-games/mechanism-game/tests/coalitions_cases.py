"""Each record challenges a distinct cooperative or voting check."""


def cases(lines):
    def edit(name, start, *values):
        fields = lines[name].split()
        if start < 0:
            start += len(fields)
        fields[start:start + len(values)] = map(str, values)
        return " ".join(fields)

    yield "tu-empty", edit("airport", 3, 1)
    yield "tu-marginal", edit("glove", 19, "2/3", "1/3")
    yield "tu-false-strict", edit("glove", 23, 2)
    yield "tu-false-convex", edit("glove", 24, 1)
    yield "tu-block", edit("glove-asymmetric", -3, "1/10000000", 0, "9999999/10000000")
    yield "tu-efficiency", edit("dummy", -1, 1)

    # The two disjoint left/right pairs exactly exhaust the grand worth.
    base = lines["glove"].split()[:-5]
    yield "tu-equal", " ".join(base + "1 2 5 1 10 1 2".split())
    majority = lines["majority"].split()
    yield "tu-zero", " ".join(majority[:-8] + ["4", "1", "0"] + majority[-7:])
    yield "tu-overcover", edit("majority", -6, 1, 5, "1/2", 6, "1/2", 2)
    yield "tu-duplicate", edit("apex", -3, 9)
    yield "tu-worth", edit("weighted-voting", -1, "3/2")
    yield "cycle-duplicate", edit("majority-cycle", 2, 1)
    yield "cycle-margin", edit("majority-cycle", -1, 2)
    yield "cycle-missing", edit("majority-cycle", 2, 2, 1, 0)
    yield "borda-score", edit("borda", -3, 0, 1, 2)
    yield "borda-votes", edit("borda", -9, 1, 2, 0, 0, 1, 2)
    yield "borda-decision", edit("borda", -9, *lines["borda"].split()[4:13])
    yield "arrow-index", edit("arrow-2", 3, 7)
    yield "arrow-survivor", edit("arrow-2", -2, 20)
    yield "arrow-count", edit("arrow-3", 3, 4)
    yield "arrow-dictator", edit("arrow-3", -1, 233015)


def mutations():
    py, c = "python/coalitions.py", "c/coalitions.h"
    yield py, "factorial(n) * phi[i]", "factorial(n - 1) * phi[i]"
    yield py, "min(_core_slacks(allocation, v)) >= 0", "min(_core_slacks(allocation, v)) >= -1"
    yield py, "value > v[full]", "value >= v[full]"
    yield py, "weight > 0", "weight >= 0"
    yield py, "sum(odd) == 1", "sum(odd) >= 1"
    yield py, "r.integer(0, limit) == count", "r.integer(0, limit) >= count"
    yield py, "votes[0] == votes[1]", "votes[0] != votes[1]"
    yield c, "mul(phi[i], num(fact[n]))", "mul(phi[i], num(fact[n - 1]))"
    yield c, "t_core(n, worth, x) >= 1", "t_core(n, worth, x) >= 0"
    yield c, "cmp(value, worth[full]) > 0", "cmp(value, worth[full]) >= 0"
    yield c, "cmp(weight[last], num(0)) > 0", "cmp(weight[last], num(0)) >= 0"
    yield c, "!cmp(cover, num(1))", "cmp(cover, num(1)) >= 0"
    yield c, "first == integer(0, 36)", "first <= integer(0, 36)"
    yield c, "individual[0] == individual[1]", "individual[0] != individual[1]"
