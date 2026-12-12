"""Counterexamples for the saddle-point and bimatrix predicates."""


def cases(lines):
    def edit(name, changes):
        fields = lines[name].split()
        for i, token in changes.items():
            fields[i] = token
        return " ".join(fields)

    # Replace one unused pure action in a valid minimax game. Its payoff
    # changes by precisely the gap needed to breach the bound by 1/10^7.
    zero = lines["colonel-blotto"].split()
    zero[0] = "minimax"
    yield "row-gain", " ".join(zero[:4] + ["1/10000000"] * 21 + zero[25:])
    for i in range(21):
        zero[4 + 21 * i] = "-1/10000000"
    yield "column-gain", " ".join(zero)
    yield "wrong-blotto-score", edit("colonel-blotto", {4: "1"})
    yield "mass-gap", edit("matching-pennies", {8: "5000001/10000000"})
    yield "negative-mass", "minimax signed 2 1 0 0 -1 2 1 0"
    yield "value-gap", edit("rps", {-1: "1/10000000"})
    yield "nash-row-gain", edit("degenerate", {8: "2"})
    yield "nash-column-gain", edit("degenerate", {11: "3"})
    yield "weak-dominance", edit("defection", {4: "5"})
    yield "constant-segment", edit("nash-segment", {19: "1", 20: "0"})
    both = lines["battle-of-the-sexes"].split()
    both[12] = "2"
    yield "missing-mixed", " ".join(both[:-4])
    yield "duplicate-equilibrium", " ".join(both[:-8] + both[13:17])
    yield "infinite-set", "all-nash continuum 2 1 0 0 0 0 3 1 0 1 0 1 1 1/2 1/2 1"
    prefix = lines["chicken"].rsplit(" ", 5)[0]
    yield "disobey-row", prefix + " 1/2 1/6 1/3 0 21/2"
    yield "disobey-column", prefix + " 1/2 1/3 1/6 0 21/2"
    yield "tied-welfare", prefix + " 4/9 2/9 2/9 1/9 28/3"
    yield "claimed-welfare", edit("chicken", {-1: "11"})
    yield "zero-farkas-margin", edit("infeasible-support", {-4: "1"})
    yield "negative-farkas-term", edit("infeasible-support", {-1: "-1/2"})
    yield "off-support-term", edit("infeasible-support", {-9: "6"})


def mutations():
    py, c = "python/games.py", "c/games.h"
    yield py, "high <= value", "high <= value + 1"
    yield c, "delta <= 0", "delta <= 1"
    yield py, "reward <= gain", "reward <= gain + 1"
    yield c, "gap <= 0", "gap <= 1"
    yield py, "(xs.pop(), ys.pop()) in listed", "bool(listed)"
    yield c, "feasible == seen[s][t]", "feasible >= seen[s][t]"
    yield py, "_dot(row, p) >= _dot(other, p)", "_dot(row, p) + 1 >= _dot(other, p)"
    yield c, "cmp(follow, g_action(p, d, weights)) >= 0", "cmp(follow, g_action(p, d, weights)) >= -1"
    yield py, "require(c < 0,", "require(c <= 0,"
    yield c, "cmp(coeff[j], num(0)) < 0", "cmp(coeff[j], num(0)) <= 0"
