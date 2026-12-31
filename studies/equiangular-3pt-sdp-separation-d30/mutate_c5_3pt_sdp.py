"""In-memory, single-fault attacks against the standalone checker. No source writes."""

from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import sys

SOURCE = Path(__file__).resolve().with_name("verify_c5_3pt_sdp.py")
TESTS = []


def add(kind, probe, faults):
    for name, before, after, tag in faults:
        TESTS.append((name, kind, probe, before, after, tag))


add("certificate", "for d, row in load_rows().items(): check_row(d, row)", [
    ("relative", "31 248/3", "31 82", "table.relative"),
    ("lose-mass", "992/11 810/11", "992/11 809/11", "table.mass"),
    ("preserve-mass", "928/13 774/13", "929/13 773/13", "table.split"),
    ("control-size", "25: 50,", "25: 49,", "table.control"),
    ("dual-weight", "38 245/3", "38 246/3", "dual.coefficients"),
    ("false-88", "1519/17 89 D", "1519/17 88 D", "table.ceiling"),
    ("false-exclusion", "35 120 64 54 119 120 -", "35 120 64 54 119 120 U", "table.ceiling"),
    ("duplicate", "40 640/3", "39 640/3", "table.duplicate"),
    ("missing-row", "ROWS.strip().splitlines()", "ROWS.strip().splitlines()[1:]", "table.range"),
    ("negative-dual", "ldl([[F(w, c)]]", "ldl([[-F(w, c)]]", "dual.psd.negative"),
    ("cap-cost", "F(w, 2), F(n, 2)", "F(w, 2), F(n, 3)", "dual.free"),
    ("odd-cancellation", "F(-odd[3], odd[1]-odd[3])", "F(-odd[3], odd[1]+odd[3])", "dual.odd"),
])
add("moments", "model(31, load_rows()[31], Counter(), 6)", [
    ("pole-normalization", "pairs[-7] = F(1)", "pairs[-7] = F(2)", "pairs.mass"),
    ("remove-orbit", "return pairs, t", "t.pop((1,1,1))\n    return pairs, t", "triples.count"),
    ("asymmetry", "return pairs, t", "t[1,1,-1] += 1\n    return pairs, t", "triples.symmetry"),
    ("negative-atom", "return pairs, t", "t[7,7,7] = -1\n    return pairs, t", "triples.negative"),
    ("antipodal-cross", "t[key] = h", "t[key] = h-1", "triples.marginal"),
    ("triple-scale", "F(c*c*h*count, 4)", "F(c*h*count, 4)", "triples.marginal"),
    ("omit-repeat", "m-1+off", "m-2+off", "card.negative"),
    ("card-slack", "m-1+off", "m+off", "card.rank"),
    ("orientation", "i*j*k == 1 else minus", "i*j*k != 1 else minus", "shell.psd.negative"),
    ("shell-congruence", "F((2-c)*h*s, 4)", "F((2-c)*h*s, 3)", "shell.identity"),
    ("pseudo-rank", 'rank = ldl(mat, "shell.psd")', 'mat[0][0] += 1\n        rank = ldl(mat, "shell.psd")', "shell.identity"),
    ("residual-sign", "F(7*k-i*j, 49)", "F(7*k+i*j, 49)", "shell.identity"),
    ("lift-radius", "(k - 1)*y*p[-2]", "(k - 1)*2*y*p[-2]", "shell.psd.negative"),
    ("wrong-shell", "F(-1, 6), stop", "F(-1, 5), stop", "seidel.psd.negative"),
    ("label-count", "(1-off)+(n-1)*off", "(1-off)+(n-2)*off", "seidel.label"),
    ("anchor-normalization", "h*(1+(n-2)*r)", "h*(1+(n-3)*r)", "star.psd.negative"),
    ("anchor-schur", "F(48*h*val, 49)", "F(47*h*val, 49)", "star.schur"),
    ("pair-scale", "a = sum(pairs[v]", "a = 2*sum(pairs[v]", "pair.identity"),
])
add("ldl", "ldl([[1,1,1],[1,1,1],[1,1,2]])", [
    ("ragged", "size = len(matrix)", "matrix[1].pop()\n    size = len(matrix)", "ldl.shape"),
    ("boolean", "size = len(matrix)", "matrix[0][0] = True\n    size = len(matrix)", "ldl.type"),
    ("asymmetric", "size = len(matrix)", "matrix[1][0] = 2\n    size = len(matrix)", "ldl.symmetry"),
    ("null-coupling", "size = len(matrix)", "matrix[1][2] = matrix[2][1] = 2\n    size = len(matrix)", "ldl.null"),
    ("small-negative", "size = len(matrix)", "matrix[2][2] = 1-F(1,10**70)\n    size = len(matrix)", "ldl.negative"),
])
add("polynomial", "universal()", [
    ("defect-in-mass", "(a-1)**2*(d+a)", "(a-1)**2*(d-a)", "poly.mass"),
    ("zonal", "(k-1)*u*u*factor", "k*u*u*factor", "poly.pair2"),
    ("odd-anchor", "clear_p(d-1, a-1, -1)", "clear_p(d-1, a-1, 1)", "poly.anchor1"),
    ("dimension", "clear_p(d-1, a+1, 1)", "clear_p(d, a+1, 1)", "poly.anchor2"),
    ("sixth-moment", "+ 15*r**3", "+ 150*r**3", "poly.sign"),
    ("wrong-endpoint", "u = a + (a*a - 2)*z", "u = a + (a*a - 1)*z", "poly.sign"),
    ("drop-fifth", "anchor(4), anchor(5), tail", "anchor(4), tail", "poly.inventory"),
])
add("hybrid", "spectral_case(31, 82)", [
    ("width", "2204+50*n", "2205+50*n", "hybrid.width"),
    ("variance", "center = F(n+48, 7)", "center = F(n+47, 7)", "hybrid.variance"),
    ("cubic", "343*n-7*n", "342*n-7*n", "hybrid.cubic"),
    ("norm", "limit = F(24*n", "limit = F(2*n", "hybrid.norm"),
])
add("hybrid", "matched_moments(load_rows())", [
    ("matched-trace", "[16, 17]", "[15, 18]", "match.traces"),
    ("clique-error", "(35, 16, 10, 5, 4)", "(35, 16, 10, 5, 5)", "match.graph"),
    ("overlap", "(35, 16, 10, 5, 4)", "(75, 16, 10, 5, 4)", "graph.partition"),
    ("triangle-switch", "comb(k, 3) + (n-k)", "comb(k, 3) + (n-k+1)", "graph.triangles"),
    ("orientation-factor", "(n-2)-12*count", "(n-2)-6*count", "match.cubic"),
])
add("controls", "control(21, construction(21))", [
    ("quadric", "if d == 21 else 0", "if d == 28 else 0", "control.size"),
    ("seidel-diagonal", "0 if i == j else sign", "1 if i == j else sign", "control.seidel"),
    ("one-edge", "0 if i == j else sign(i, j)", "0 if i == j else (-1 if {i,j} == {points[0],points[1]} else 1)*sign(i,j)", "control.square"),
    ("shift", "v+7*int(i == j)", "v+8*int(i == j)", "control.rank"),
])
add("controls", "control(25, construction(25))", [
    ("paley-field", "x*x-y*y", "x*x+y*y", "control.field"),
])
add("local", "dimension30()", [
    ("wrong-defect", "75, 30, 8", "75, 30, 9", "local.parameters"),
    ("local-identity", "32*v+(14+2*x)*q", "32*v+(14-2*x)*q", "local.identity"),
    ("sturm-truncate", "range(1, 6):\n        cap", "range(1, 5):\n        cap", "local.coverage"),
    ("lost-case", "local_cut(spec) for spec in cases", "local_cut(spec) for spec in cases[1:]", "local.visited"),
    ("replace-case", "local_cut(spec) for spec in cases", "local_cut(cases[0]) for spec in cases", "local.visited"),
    ("residue", "int(tr)*3 % 8", "int(tr)*5 % 8", "local.residue"),
    ("simple-root", "4*x*x-12*x+4", "4*x*x-10*x+4", "local.special_trace"),
    ("negative-budget", "6*k-1", "7*k-1", "local.negative_budget"),
    ("eigenvalue-window", "F(5, 4), -F(9, 4)", "F(3, 2), -F(5, 2)", "local.interval"),
    ("wrong-upper", "110*size + 5*", "112*size + 5*", "local.subset"),
    ("subset-scale", "F(4*size*(size+excess), 5)", "F(5*size*(size+excess), 5)", "local.subset"),
    ("disable-old", "old = slack > 0", "old = slack < 0", "local.old"),
    ("summary-total", "1, 1, 6, 291", "1, 1, 5, 291", "local.table"),
    ("margin-minimum", "630, F(318, 5)", "630, F(319, 5)", "local.margins"),
    ("local-hash", 'LOCAL_PIN = "29b1', 'LOCAL_PIN = "29b2', "local.digest"),
])
add("parity", "parity(load_rows())", [
    ("unit-coefficient", "trace = 4*(zeros*m*m", "trace = 5*(zeros*m*m", "parity.unit"),
    ("zero-budget", "2*n-other-tau-2*ones", "2*n-other-tau-3*ones", "parity.zero_profile"),
    ("residue-cut", "[slack, 4*m, 4]", "[-slack, 4*m, 4]", "parity.residue"),
    ("miss-multiplicity", "36: 44, 38: 32", "36: 43, 38: 32", "parity.count"),
    ("truncate-ledger", "len(ledger) == 85", "len(ledger) == 84", "parity.coverage"),
    ("ledger-hash", 'LEDGER_PIN = "d52d', 'LEDGER_PIN = "d52c', "parity.ledger"),
])
add("pinned", "inventory(dict(dimensions=27,codes=108,shell=7020,pair=7020,shell_rank=10398,seidel=3510,star=3510,atoms=2106))", [
    ("rank-pin", '"shell_rank": 10398', '"shell_rank": 10397', "audit.tally"),
    ("block-pin", '"seidel": 3510', '"seidel": 3509', "audit.tally"),
    ("degree-pin", "DEGREE = 64", "DEGREE = 62", "audit.tally"),
    ("atoms-pin", '"atoms": 2106', '"atoms": 2105', "audit.tally"),
])
add("pinned", "hybrid(load_rows())", [
    ("hybrid-skip", "range(d, n+1)", "range(d, n)", "hybrid.coverage"),
    ("tail-pin", "F(28031, 196992)", "F(28030, 196992)", "hybrid.tail"),
])


def run(source, probe):
    module = {"__name__": "isolated_mutation"}
    exec(compile(source, str(SOURCE), "exec"), module)
    try:
        exec(probe, module)
    except module["Failure"] as err:
        return err.args[0] if len(err.args) == 1 else "invalid diagnostic"
    return None


def audit():
    original = SOURCE.read_text(encoding="utf-8")
    names, edits, controls = set(), set(), set()
    survivors, wrong, killed = [], [], []
    for name, group, probe, old, new, tag in TESTS:
        if name in names or old == new or (old, new) in edits or original.count(old) != 1:
            raise RuntimeError(("malformed mutation", name, original.count(old)))
        names.add(name)
        edits.add((old, new))
        if probe not in controls:
            if run(original, probe) is not None:
                raise RuntimeError(("control failed", probe))
            controls.add(probe)
        try:
            actual = run(original.replace(old, new), probe)
        except Exception as err:
            actual = "unexpected " + type(err).__name__ + " " + str(err)
        if actual is None:
            survivors.append(name)
        elif actual != tag:
            wrong.append([name, tag, actual])
        else:
            killed.append([name, tag])
    return dict(total=len(TESTS), controls=len(controls), groups=dict(Counter(t[1] for t in TESTS)),
                killed=len(killed), survivors=survivors, misattributed=wrong, diagnostics=killed,
                plan_sha256=sha256(json.dumps(TESTS, separators=(",", ":")).encode()).hexdigest())


def main(args):
    if args in (["-h"], ["--help"]):
        print("usage: mutate_c5_3pt_sdp.py")
        return 0
    if args:
        print("usage: mutate_c5_3pt_sdp.py", file=sys.stderr)
        return 2
    result = audit()
    print(json.dumps(result, sort_keys=True, separators=(",", ":")))
    return int(result["total"] != result["killed"] or result["killed"] < 30)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
