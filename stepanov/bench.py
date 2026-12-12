"""Fixed, reproducible benchmark grid and exact sharpness ledger."""

from . import kakeya, slice_rank
from .construct import construct


def examples():
    # Matched ablation of multiplicity on a single nonsymmetric elliptic model.
    for m in (1, 2, 4, 8):
        yield f"sweep-29-m{m}", construct("quad", 29, [0], [1, 1, 0, 1], m)
    for g in (1, 2, 3):
        f = [0, 1] + [0]*(2*g-1) + [1]
        for p, m in ((43, 6), (59, 7), (101, 10)):
            yield f"prime-{p}-g{g}", construct("quad", p, [0], f, m)
        for m in (6, 7, 8):
            yield f"jets-49-g{g}-m{m}", construct("quad", 7, [3, 0], f, m)
        for p, a in ((7, 3), (11, 2), (13, 2)):
            yield f"square-{p*p}-g{g}", construct("quad", p, [a, 0], f, p, square=True)
    yield "jets-25-g2-m4", construct("quad", 5, [2, 0], [0, 1, 0, 0, 0, 1], 4)
    models = [
        (2, [1, 1, 0, 0], [0, 1, 0, 1], 4, 0),
        (2, [1, 0, 1, 0, 0], [0, 1], 6, 1),
        (2, [1, 1, 0, 0, 0, 0], [0, 1, 0, 1], 8, 0),
        (3, [1, 1, 0], [0, 1, 1], 5, 0),
        (3, [1, 1, 0, 0], [0, 1, 0, 0, 1], 9, 0),
        (3, [1, 1, 0, 0], [0, 1], 9, 1),
        (5, [2, 0], [0, 1, 1], 4, 0),
        (5, [2, 0], [0, 1], 5, 1),
        (5, [2, 0], [0, 1], 4, 2),
    ]
    for p, mod, f, m, c in models:
        q = p**len(mod)
        name = f"kloosterman-{q}-c{c}" if c else f"additive-{q}"
        yield name, construct("as", p, mod, f, m, c)
    for r in kakeya.generate():
        yield "kakeya-{q}-{n}-m{m}".format(**r), r
    for r in slice_rank.generate():
        yield "slice-{p}-{n}".format(**r), r


def audit(records):
    """Keep every twist visible. Use integers even for ratios and radicals."""
    lines = [
        "# Sharpness ledger",
        "",
        "Each row is a smooth projective count, including the fibres over poles.",
        "The links contain the full auxiliaries and norms. Index zero is the original",
        "curve. Later indices denote the nonsquare twist or the trace shift.",
        "The columns give genus, multiplicity, normalised norm degree, lower bound,",
        "count, upper bound, integer Weil endpoint and both signed upper gaps.",
        "With $b$ points over poles, the unfloored bound is $b+D/m$.",
        "The exact real gap to Weil is $U-q-1-2g\\sqrt q$.",
        "",
        "| Certificate | Index | q | g | m | D | L | N | U | W | U−N | U−W |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
    ]
    energy = []
    for name, r in sorted(records.items()):
        if r["kind"] != "curve":
            continue
        link = f"[{name}](certificates/{name}.json)"
        q = r["p"]**len(r["modulus"])
        for i, t in enumerate(r["twists"]):
            values = [link, i, q, r["genus"], r["m"]]
            values += [t[k] for k in ("degree", "lower", "actual", "upper", "weil", "gap", "delta")]
            lines.append("| " + " | ".join(map(str, values)) + " |")
        if r["additive2"]:
            numbers = r["additive2"]
            if r["p"] == 5:
                def radical(a, b):
                    return f"$({a}{b:+d}\\sqrt5)/2$" if b else str(a//2)
                numbers = [radical(*numbers[:2]), radical(*numbers[2:])]
            energy.append(f"| {link} | {numbers[0]} | {numbers[1]} |")
    lines += ["", "## Standard additive character", "",
              "Both columns are squared magnitudes. The bound uses only the certified",
              "upper bounds on the trace bins and the size of the summation domain.", "",
              "| Certificate | Exact | Upper bound |", "|---|---:|---:|", *energy, ""]
    return "\n".join(lines).encode()
