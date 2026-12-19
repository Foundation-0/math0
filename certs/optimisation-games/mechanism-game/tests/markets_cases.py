"""Adversarial auction prices, incentive claims, stable outcomes and reports."""


def cases(lines):
    for name, index, token, label in (
        ("complements", 2, "1/4", "nonzero-empty-bundle"),
        ("complements", 3, "5", "disposal"),
        ("complements", 34, "97", "inefficient-winner"),
        ("complements", 35, "21", "wrong-welfare"),
        ("complements", 36, "19", "outside-option"),
        ("complements", 37, "0", "missed-externality"),
        ("complements", 38, "32", "lie-keeps-good"),
        ("complements", 39, "1", "lie-pays-too-much"),
        ("shading", 38, "25/8", "overbid-singleton"),
        ("shading", -1, "1", "shading-gain"),
        ("uniform-2", 3, "1", "truth-in-first-price"),
        ("uniform-4", 4, "1/3", "envelope-rent"),
        ("uniform-4", 5, "2/3", "second-price-coefficient"),
        ("uniform-4", 6, "4", "utility-derivative"),
        ("uniform-4", 7, "1/3", "aggregate-revenue"),
        ("stable-8", 3, "1", "duplicate-preference"),
        ("stable-6", 3, "6", "partner-range"),
        ("stable-3", -8, "2", "unaffected-woman"),
    ):
        row = lines[name].split()
        row[index] = token
        yield label, " ".join(row)

    row = lines["shading"].split()
    row[37:45] = row[2:10]
    row[-1] = "0"
    yield "shading-without-gain", " ".join(row)

    row = lines["stable-3"].split()
    row[21:24], row[24:27] = row[24:27], row[21:24]
    yield "stable-but-wrong-proposer", " ".join(row)
    row[21:24] = row[24:27]
    yield "duplicate-stable-outcome", " ".join(row)

    row = lines["stable-6"].split()
    row[-13:-7] = row[39:45]
    yield "truthful-woman", " ".join(row)
    row = lines["stable-3"].split()
    row[-3:] = row[3:6]
    yield "man-cannot-force-outcome", " ".join(row)


def mutations():
    py, c = "python/markets.py", "c/markets.h"
    yield py, "outside - welfare(table, win, i)\n", "outside + welfare(table, win, i)\n"
    yield c, "sub(outside, m_others(table, win, i))", "add(outside, m_others(table, win, i))"
    yield py, "utility >= row[", "utility > row["
    yield c, "cmp(u, deviation) >= 0", "cmp(u, deviation) > 0"
    yield py, "gain > 0", "gain >= 0"
    yield c, "cmp(gain, num(0)) > 0", "cmp(gain, num(0)) >= 0"
    yield py, "(n + 1) * revenue", "(n - 1) * revenue"
    yield c, "num(n + 1)", "num(n - 1)"
    yield py, "rank[j][i] < rank[j][old]", "rank[j][i] > rank[j][old]"
    yield c, "w->rw[j][i] < w->rw[j][old]", "w->rw[j][i] > w->rw[j][old]"
    yield (py, "list(stable_set(changed, women)) == [first]",
           "first in stable_set(changed, women)")
    yield (c, "m_stable(&altered, a) && m_count(&altered, NULL, p, 0, 0) == 1",
           "m_stable(&altered, a) && m_count(&altered, NULL, p, 0, 0) >= 1")
