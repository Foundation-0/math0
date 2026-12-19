"""Check individual JSON Lines certificates by recomputing their mathematical claims."""

from collections import Counter
from fractions import Fraction
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "src"))
from martingale.finite import Filtration
from martingale.growth import growth_sign, kelly
from martingale.rounding import contrast
from martingale.ruin import doubling, ruin, stopped_walk


def require(ok, message):
    if not ok:
        raise ValueError(message)


def rational(s):
    if type(s) is not str or not re.fullmatch(r"-?[0-9]{1,100}(/[1-9][0-9]{0,99})?", s):
        raise ValueError("expected a fraction string")
    x = Fraction(s)
    require(str(x) == s, "fraction must be in lowest terms")
    return x


def integer(n, low=0, high=4096):
    require(type(n) is int and low <= n <= high, "integer outside record limits")
    return n


def array(row, size=None):
    require(type(row) is list and (size is None or len(row) == size), "invalid row")
    return row


def fields(r, names):
    require(r.keys() == {"kind", *names.split()}, "missing or unexpected fields")


def compare(r, claims):
    for field, value in claims.items():
        require(rational(r[field]) == value, f"incorrect {field}")


def matrix(rows, n, t):
    return tuple(tuple(rational(x) for x in array(row, n)) for row in array(rows, t + 1))


def process(r):
    mass = tuple(map(rational, array(r["law"])))
    n = integer(len(mass), 1, 256)
    t = integer(len(array(r["atoms"])) - 1, 0, 64)
    atoms = tuple(tuple(map(integer, array(row, n))) for row in r["atoms"])
    return Filtration(mass, atoms), matrix(r["process"], n, t)


def tree(r):
    kind = r.get("relation")
    extra = " stop stopped" if kind == "martingale" else ""
    fields(r, "law atoms process relation noise drift level hit max2 terminal terminal2" + extra)
    f, x = process(r)
    f.check(x, kind)
    n, t = len(x[0]), f.horizon
    m, a = matrix(r["noise"], n, t), matrix(r["drift"], n, t)
    f.check_decomposition(x, m, a)
    require(f.decompose(x) == (m, a), "inconsistent predictable projection")

    c = rational(r["level"])
    maxima = tuple(map(max, zip(*x)))
    hit = f.expect(tuple(int(z >= c) for z in maxima))
    terminal = f.expect(x[-1])
    max2 = f.expect(tuple(z**2 for z in maxima))
    terminal2 = f.expect(tuple(z**2 for z in x[-1]))
    compare(r, dict(hit=hit, max2=max2, terminal=terminal, terminal2=terminal2))
    if kind != "supermartingale":
        require(f.doob(x, c) == (hit, c * hit, terminal), "incorrect Doob bound")
        require(f.l2(x) == (max2, 4 * terminal2), "incorrect quadratic bound")
    if kind != "submartingale":
        require(f.ville(x, c) == (hit, c * hit, x[0][0]), "incorrect Ville bound")
    if kind == "martingale":
        stop = array(r["stop"], n)
        compare(r, {"stopped": f.optional(x, stop)})
        for s, path in zip(stop, zip(*x)):
            first = next((j for j, z in enumerate(path) if z >= c), t)
            require(s == first, "expected first crossing or horizon")


def obstruction(r):
    fields(r, "law atoms process stop stopped noise drift")
    f, x = process(r)
    f.check(x)
    require(f.horizon == 1 and x[0][0] == 0, "expected a one-step fair game from zero")
    n = len(x[0])
    stop = [integer(s, 0, 1) for s in array(r["stop"], n)]
    require(len(set(stop)) > 1, "no lookahead at time zero")
    fake = f.expect(tuple(x[s][i] for i, s in enumerate(stop)))
    require(fake > 0 and fake == rational(r["stopped"]), "missing spurious gain")
    m, a = matrix(r["noise"], n, 1), matrix(r["drift"], n, 1)
    require(a == x and not any(m[0] + m[1]), "expected a transfer of all noise to drift")
    f.check(m)
    for check, args in [(f.check_stop, (stop,)), (f.check_decomposition, (x, m, a))]:
        try:
            check(*args)
        except ValueError:
            continue
        raise ValueError("accepted an anticipative claim")


def azuma(r):
    fields(r, "law atoms process bounds deviation tail upper")
    f, x = process(r)
    b = tuple(map(rational, array(r["bounds"], f.horizon)))
    d = rational(r["deviation"])
    variance = sum(z**2 for z in b)
    require(variance > 0 and d > 0, "invalid concentration parameters")
    exponent = d**2 / (2 * variance)
    # Reject inconsistent inputs before expanding a potentially long rational series.
    upper = 1 / (1 + exponent + exponent**2 / 2 + exponent**3 / 6)
    compare(r, dict(upper=upper))
    tail, lo, hi = f.azuma(x, b, d)
    compare(r, dict(tail=tail))
    require(tail <= lo <= hi < 1 and lo <= upper < 1, "invalid concentration bounds")


def walk(r):
    fields(r, "start barrier steps hit duration block_tail stopped_hit stopped_ruin stopped_time")
    a, n, steps = integer(r["start"]), integer(r["barrier"], 1, 256), integer(r["steps"], 0, 256)
    compare(r, ruin(a, n))
    stopped = stopped_walk(a, n, steps)
    compare(r, dict(stopped_hit=stopped["hit"], stopped_ruin=stopped["ruined"],
                    stopped_time=stopped["duration"]))


def truncated(r):
    fields(r, "steps loss loss_prob win_prob mean tail_mass")
    compare(r, doubling(integer(r["steps"], 1, 300)))


def growth(r):
    fields(r, "p bet star zero_lo zero_hi gap sign")
    p, bet = rational(r["p"]), rational(r["bet"])
    require(p.denominator <= 1024, "probability denominator too large")
    cert = kelly(p, bet)
    compare(r, dict(star=cert["star"], gap=cert["gap_lower"]))
    require(cert["gap_lower"] > 0 and cert["opt_lower"] > cert["bet_upper"],
            "log enclosures must separate the two growth rates")
    require(integer(r["sign"], -1, 1) == growth_sign(p, bet), "incorrect growth sign")
    lo, hi = rational(r["zero_lo"]), rational(r["zero_hi"])
    require(hi - lo == Fraction(1, 2**24) and (lo * 2**24).denominator == 1,
            "expected adjacent dyadic grid points")
    require(cert["star"] < lo < hi <= 1 and growth_sign(p, lo) > 0 > growth_sign(p, hi),
            "interval does not isolate the positive zero")


def rounding(r):
    fields(r, "precision p reward exact rounded mass tenths")
    compare(r, contrast(integer(r["precision"]), rational(r["p"]), integer(r["reward"], 1, 2**24)))


CHECKS = {"tree": tree, "azuma": azuma, "ruin": walk, "doubling": truncated,
          "kelly": growth, "rounding": rounding, "obstruction": obstruction}


def unique(pairs):
    result = dict(pairs)
    require(len(pairs) == len(result), "duplicate key")
    return result


def invalid_number(_):
    raise ValueError("floating-point token")


def verify_line(line):
    require(len(line) <= 65536, "record too long")
    try:
        r = json.loads(line, object_pairs_hook=unique, parse_float=invalid_number,
                       parse_constant=invalid_number)
    except RecursionError as exc:
        raise ValueError("record nested too deeply") from exc
    require(type(r) is dict and type(r.get("kind")) is str and r["kind"] in CHECKS,
            "unknown record kind")
    CHECKS[r["kind"]](r)
    return r["kind"]


def verify_file(path):
    counts = Counter()
    with path.open("rb") as source:
        while line := source.readline(65537):
            try:
                counts[verify_line(line.decode("ascii"))] += 1
            except (ValueError, ArithmeticError) as exc:
                raise ValueError(f"line {sum(counts.values()) + 1}: {exc}") from exc
    require(bool(counts), "empty certificate file")
    return counts


if __name__ == "__main__":
    if len(sys.argv) > 2:
        raise SystemExit("usage: verify.py [certificates.jsonl]")
    try:
        path = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / "data" / "certificates.jsonl"
        counts = verify_file(path)
    except (OSError, ValueError) as exc:
        raise SystemExit(str(exc)) from exc
    print(f"verified {sum(counts.values())} records", dict(sorted(counts.items())))
