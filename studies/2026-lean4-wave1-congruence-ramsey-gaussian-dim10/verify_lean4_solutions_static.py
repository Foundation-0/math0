#!/usr/bin/env python3
"""Exact source and arithmetic sanity checks. No compilation. Python 3.10+."""
from fractions import Fraction as Q
import hashlib
import itertools as it
import json
import math
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parent
REF = ROOT / "refs" / "ComparatorChallenges"
# Qualified theorem, prefix size and digest, source digest, literal header, closing bytes.
PIN = {
    'FiniteCongruenceGraph': ('OAI.FiniteCongruence.graph_criterion', 2595,
        '746a193341b7100c72604e02deb14a22994726d9e913333e51724d08b9ceb37b',
        '2ee495def2e1228bf13df520f6c66699ec22b2cd3bc1ae7383a30957aae9f967',
        'theorem graph_criterion (Lat : Type) [Fintype Lat] [Lattice Lat] [OrderBot Lat] :\n    Representable Lat ↔ HasGraphWitness Lat := by\n',
        '\nend FiniteCongruence\n\nend OAI\n'),
    'EuclideanRamseyNine': ('OAI.EuclideanRamsey.NineStatement.nine_circle_configuration', 669,
        '0084924b86ca084aa5e31902ad304929211d009764351c5d680afb431f64d110',
        'ab8ee7f671e70ade5db03334815dad6f6fc96010e2889b8be3b9fe2f81d99976',
        'theorem nine_circle_configuration (t : Fin 9 → ℝ)\n    (ht : AlgebraicIndependent ℚ t) :\n    Function.Injective (literalCircleConfig t) ∧\n      (∀ i, dist (literalCircleConfig t i) 0 = 1) ∧\n      ¬ Ramsey (literalCircleConfig t) := by\n',
        '\nend NineStatement\nend EuclideanRamsey\n\nend\n\nend OAI\n'),
    'GaussianFiniteEntropy': ('OAI.RepeatedLocalization.FiniteEntropy.finite_expected_regularization', 9052,
        '1b40add83ef818f2027e3335c69ee90373deb6aed13081fa455c78fd5a559e41',
        '37eff76b72a2653affad98f7855e40a1bb1e518df2bf9b9ccdfd780e7b6e54b5',
        'theorem finite_expected_regularization : FiniteEntropyStatement := by\n',
        '\nend FiniteEntropy\n\nend RepeatedLocalization\n\nend OAI\n'),
    'DimensionTenPair': ('OAI.DimensionTen.main_pair', 4289,
        'd150264dcb99b03b737f0ccc3ec5a806f4a50972b794b4318c90e59a5014cbb9',
        '0b18f44a8ed5a3f80b005b35c36257f415a3741d8027616a026c1125c3daf269',
        'theorem main_pair :\n    ∃ Φ₁ Φ₂ : Mat 10 → Mat 10,\n      Φ₁ = phiOne ∧ Φ₂ = phiTwo ∧ PPT Φ₁ ∧ PPT Φ₂ ∧\n      (let Z := choi (Φ₂ ∘ Φ₁)\n       Z ≠ 0 ∧\n       (∀ u v : Fin 10 → ℂ, ∀ w : Fin 10 × Fin 10 → ℂ,\n         Z *ᵥ w = productVector u v → u = 0 ∨ v = 0) ∧\n       ¬ EntanglementBreaking (Φ₂ ∘ Φ₁)) := by\n',
        '\nend DimensionTen\nend\n\nend OAI\n'),
}
FULL = {"FiniteCongruenceGraph", "EuclideanRamseyNine", "GaussianFiniteEntropy"}
BAD = re.compile("sorry|admit|axiom|unsafe|native_decide|ofReduceBool|ofReduceNat", re.I)
PAIRS = dict(zip("([{⟨⦃⌊⟪", ")]}⟩⦄⌋⟫", strict=True))


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def mask(s):
    buf, stack = [], []
    depth = i = 0
    string = False
    while i < len(s):
        c, pair = s[i], s[i:i+2]
        if string:
            if c == "\\":
                buf.extend("  ")
                i += 2
                continue
            string = c != '"'
        elif pair == "/-" or pair == "-/":
            depth += 1 if pair == "/-" else -1
            check(depth >= 0, "extra comment closer")
            i += 2
            buf.extend("  ")
            continue
        elif not depth:
            if pair == "--":
                j = s.find("\n", i)
                j = len(s) if j < 0 else j
                buf.extend(" "*(j-i))
                i = j
                continue
            string = c == '"'
            if c in PAIRS:
                stack.append(PAIRS[c])
            if c in PAIRS.values():
                check(stack and stack.pop() == c, f"delimiter at character {i}")
        buf.append(" " if (depth or string) and c != "\n" else c)
        i += 1
    check(not stack and not depth and not string, "unterminated construct")
    return "".join(buf)


def audit(name, path):
    full, n, prefix, digest, sig, tail = PIN[name]
    data = path.read_bytes()
    s = data.decode()
    check(hashlib.sha256(data[:n]).hexdigest() == prefix, name+" prefix")
    check(s.endswith(tail), name+" suffix")
    check(not BAD.search(s), "forbidden substring")
    code = mask(s)
    extra = code[len(data[:n].decode()):]
    check(not re.search(r"(?m)^\s*(import|opaque|syntax|macro|elab|run_cmd|initialize|"
                        r"postulate|constant|extern|inductive\s+False)\b", extra), "unsupported command")
    for line in extra.splitlines():
        if line.strip().startswith("set_option"):
            check(re.fullmatch(r"set_option (?:maxHeartbeats [1-9][0-9_]*|backward.isDefEq.respectTransparency false)(?: in)?",
                               line.strip()), "unsupported option " + line)
    targets = list(re.finditer(r"(?m)^theorem "+full.split(".")[-1]+r"\b", code))
    check(len(targets) == int(name in FULL), name+" declaration count")
    if name in FULL:
        i = targets[0].start()
        check(s.startswith(sig, i) and code.startswith(sig, i), "header drift")
        check(code[i+len(sig):-len(tail)].strip(), "empty proof")
        stack = []
        for line in code[:i].splitlines():
            command = re.fullmatch(r"(namespace|end|(?:noncomputable )?section)(?: (\w+))?", line.strip())
            if not command:
                continue
            kind, label = command.groups()
            if kind == "end":
                check(stack and stack[-1][1] == label, "mismatched end")
                stack.pop()
            else:
                stack.append((kind, label))
        ns = [label for kind, label in stack if kind == "namespace"]
        check(ns == full.split(".")[:-1], "unexpected namespace")
    else:
        for lemma in ("fixed_ppt", "fixed_nonzero", "product_formula", "pair_from_tests",
                      "all_minors", "form_vanish", "minor_cast", "pair_from_polynomials",
                      "all_perms", "root_transport", "coordinate_degree", "block_inverse",
                      "coordinate_minor", "zero_from_eval", "form_bound", "quotient_bound",
                      "packedForm_eq", "packed_checks", "form_divisible", "pair_from_two_primes"):
            check(len(re.findall(r"(?m)^theorem " + lemma + r"\b", extra)) == 1,
                  "missing or duplicate supporting lemma " + lemma)
        check(len(re.findall(r"\bdecide\b", extra)) == 44, "finite decision inventory")
        batches = re.findall(
            r"(?m)^private theorem check([0-5])([0-5]) : ∀ a b : Fin 6, "
            r"packedCheck \(([0-5]), ([0-5])\) \(a, b\) := by\n  unfold packedCheck\n  decide$", extra)
        check(batches == [(str(i), str(j), str(i), str(j)) for i, j in it.product(range(6), repeat=2)],
              "incomplete finite batches")
        check("coordinate_minor form_divisible (root_transport" in extra,
              "missing arithmetic specialization")
        compact_arithmetic(extra)
    if REF.is_dir():
        orig = (REF / (name+".lean")).read_bytes()
        check(hashlib.sha256(orig).hexdigest() == digest, "upstream hash")
        check(orig[:n] == data[:n] and orig.count(sig.encode()) == 1, "upstream mismatch")
        meta = REF / (name+".json")
        if meta.is_file():
            check(json.loads(meta.read_bytes())["theorem_names"] == [full], "metadata")
    print(name, "prefix=exact", "header=exact" if name in FULL else "support_only target=absent",
          "uncompiled_source")


def graphs():
    # Bit sets for levels. Joining two distinct M3 atoms yields top.
    for levels, edges, valid in [([0], [], True), ([0,1], [1,1,1], True),
            ([0,1,2,3], [1,3,2], True), ([0,1,2,4,7], [1,2,4], True),
            ([0,1,2,3], [1,3,3,3,3,2], False)]:
        v = range({0:1, 3:3, 6:4}[len(edges)])
        pairs = list(it.combinations(v,2))
        c = [[0 for j in v] for i in v]
        for (i,j), x in zip(pairs,edges,strict=True):
            c[i][j] = c[j][i] = x

        def join(a,b):
            return a|b if a|b in levels else levels[-1]

        def le(a,b):
            return a&b == a

        for i,j,k in it.product(v,repeat=3):
            check((c[i][j] == 0) == (i == j) and c[i][j] == c[j][i] and
                  le(c[i][j],join(c[i][k],c[k][j])), "color axioms")
        for a,b in it.product(levels,repeat=2):
            check(le(a,b) or any(le(x,a) and not le(x,b) for x in edges), "separation")
        maps = [g for g in it.product(v,repeat=len(v))
                if all(le(c[g[i]][g[j]], c[i][j]) for i,j in pairs)]
        good = True
        # Orientation and diagonal seeds disappear under equivalence closure.
        for flags in it.product([False,True], repeat=len(pairs)):
            rel = [[i == j for j in v] for i in v]
            level = 0
            for (i,j), yes in zip(pairs,flags,strict=True):
                if yes:
                    level = join(level,c[i][j])
                    for g in maps:
                        rel[g[i]][g[j]] = rel[g[j]][g[i]] = True
            for k,i,j in it.product(v,repeat=3):
                rel[i][j] |= rel[i][k] and rel[k][j]
            good &= all(rel[i][j] == le(c[i][j],level) for i,j in pairs)
        check(good == valid, "connectivity control")


def circle():
    # Pairs of rationals represent complex numbers.
    one, zero = (Q(1),Q(0)), (Q(0),Q(0))

    def mul(*terms):
        x,y = one
        for a,b in terms:
            x,y = x*a-y*b, x*b+y*a
        return x,y

    def inv(t):
        x,y = t
        return x/(x*x+y*y), -y/(x*x+y*y)

    nodes = []
    for t in map(Q, range(-3,4)):
        z = (1-t*t)/(1+t*t), 2*t/(1+t*t)
        nodes.append(z)
        check(mul(z,(z[0],-z[1])) == one, "circle")
        dt = mul(z,z,z,(1,-t),(1,-t),(Q(1,2),0))
        check(mul((0,2),dt,inv(mul((1,-t),(1,-t)))) == mul((0,1),z,z,z), "tangent")
    weights = [inv(mul(*((x-a,y-b) for a,b in nodes if (a,b) != (x,y)))) for x,y in nodes]
    for k in range(7):
        terms = [mul(w,*([z]*k)) for w,z in zip(weights,nodes,strict=True)]
        check(tuple(map(sum,zip(*terms))) == (one if k == 6 else zero), "Vandermonde")
    check(32**7 == 34359738368 and min(abs(16-32*j) for j in (0,1)) > 7, "bins")


def entropy():
    def bounds(x):
        y = (x-1)/(x+1)
        s = sum(2*y**(2*i+1)/(2*i+1) for i in range(12))
        return s, s+2*y**25/(25*(1-y*y))
    lo,hi = bounds(Q(2))
    e = sum(Q(1,math.factorial(i)) for i in range(10))
    check(Q(6931,10000) < lo < hi < Q(6932,10000), "log 2")
    check(Q(367,1000) < 1/(e+Q(11,10*math.factorial(10))) < 1/e < Q(368,1000), "exp")
    check(Q(353,1000)**2 < Q(1,8) < Q(9,25)**2 and 3*lo/4 > Q(5198,10000)
          and 17*lo/32 > 1/e and Q(3,10)*bounds(Q(10,3))[1] < 3*lo/2*Q(7,20), "drift")
    r,s,u = Q(33,64),Q(31,64),Q(3,5)
    def entropy_lower(x):
        return x*bounds(1/x)[0]+(1-x)*bounds(1/(1-x))[0]
    check(all(Q(2,5)*r**(k-1) < Q(1,2**k) for k in range(1,7)), "retry")
    check(6*(2*hi-(1+s)*entropy_lower(r)-s*s*entropy_lower(u)) < Q(5,4) < 3*lo-2/e
          and s*r*r > Q(1,8), "dimension-two control")


def finite_tree():
    """Run the selector on laws constant on leaves of a three-dimensional grid."""
    n, levels = 3, 2
    radix = 2**n
    total = radix**levels
    flags = set()

    def mass(w, event):
        return sum((w[i] for i in event), Q(0))

    def entropy_product(w, state, scale):
        level, block, event, stopped = state
        width = radix**(levels-level)
        check(all(i//width == block for i in event), "nested grid")
        p = mass(w, event)
        # Exponentiate the contribution to KL after clearing all denominators.
        return math.prod((w[i]*width/p)**integer(scale*w[i]) for i in event)

    def integer(value):
        check(value.denominator == 1, "integral exponent")
        return value.numerator

    def split(w, state):
        level, block, event, stopped = state
        if stopped:
            return [state]
        p = mass(w, event)
        left, result = set(event), []
        for j in range(level+1, levels+1):
            width = radix**(levels-j)
            for k in sorted({i//width for i in left}):
                cells = {i for i in left if i//width == k}
                t = mass(w, cells)/p
                # A heavy ancestor has already removed every one of its leaves.
                if t*t*radix**(j-level) > 1:
                    flags.add("deep" if j-level > 1 else "immediate")
                    result.append((j, k, cells, False))
                    left.difference_update(cells)
        if left:
            stop = 2*mass(w, left) >= p
            flags.add("stop" if stop else "retry")
            result.append((level, block, left, stop))
        else:
            flags.add("zero")
        check(sum(len(s[2]) for s in result) == len(event) and
              set.union(*(s[2] for s in result)) == event, "partition")
        return result

    # The last example reaches the exact half-mass stopping boundary.
    profiles = [[1]*total, [1]+[0]*(total-1), [3]*8+[1]*16+[0]*40,
                [16]+[0]*7+[1]*48+[0]*8, [3]*8+[1]*24+[0]*32]
    for profile in profiles:
        w = [Q(i, sum(profile)) for i in profile]
        root = (0, 0, {i for i, p in enumerate(w) if p}, False)
        scale = 4*sum(profile)
        limit = entropy_product(w, root, scale)*2**scale
        states, length = [root], Q(0)
        for k in range(7):
            live = sum(mass(w, s[2]) for s in states if not s[3])
            depth = sum(s[0]*mass(w, s[2]) for s in states)
            cost = math.prod(entropy_product(w, s, scale) for s in states)
            cost *= 2**integer(scale*(live + Q(n, 4)*depth))
            check(length + 2*live <= 2 + 2*depth, "length potential")
            check(cost <= limit, "entropy potential")
            if not live:
                break
            length += live
            states = [c for s in states for c in split(w, s)]
        check(not live and length <= 2*(1+depth), "finite horizon")
        check(cost <= limit, "terminal budget")
    check(flags == {"zero", "deep", "immediate", "stop", "retry"}, "branch coverage")


def compact_arithmetic(code):
    """Bind the actual polynomial data and inverse to the finite minor test."""
    def vector(name):
        body = code.split("def " + name + " ", 1)
        check(len(body) == 2, name + " data declaration")
        value = body[1].partition(":=")[2].split("\n\n", 1)[0]
        return json.loads(value.replace("![", "["))
    f, rows, inverse = map(vector, ("elimCoeffs", "rowCoeffs", "inverse13"))
    check(len(f) == 21 and len(rows) == 10 and all(len(r) == 20 for r in rows), "degrees")
    data = json.dumps({"f": f, "R": rows}, sort_keys=True, separators=(",", ":")) + "\n"
    check(hashlib.sha256(data.encode("ascii")).hexdigest() ==
          "787edd314b5195b8decd63f700d955b9033e91ea2c886052abb797a53416c6f4", "short witness")
    check(len(inverse) == 10 and all(len(r) == 10 for r in inverse), "modular inverse shape")
    for i, j in it.product(range(10), repeat=2):
        check(sum(rows[k][i]*inverse[k][j] for k in range(10)) % 13 == int(i == j),
              "right inverse modulo 13")
    check(max(map(abs, f+sum(rows, []))) <= 10**35 and f[-1] % 13 == 12 and f[-1] % 19 == 5,
          "coefficient bounds and leading units")
    test_max = 6*6*(4*25**2)**2
    check(test_max == 225000000 and 10*test_max*10**35 <= 10**45 and
          10*20*10**35*10**45 <= 10**83 and 21*10**35*10**55 <= 10**92 and
          10**83 + 10**92 < 10**100, "packed arithmetic bounds")


def dimension():
    # The first symmetric column comes from B_0 = 6[I_4; 0]. Keep both
    # orders. Two normalization factors of sqrt(2) give a divisor of two.
    def column(a, b):
        return tuple(36*(int((a, b) == e)-int((b, a) == e))
                     for e in it.combinations(range(4), 2))
    cols = {e: column(*e) for e in it.product(range(6), repeat=2)}
    signs = (1, -1, 1, 1, -1, 1)
    entries = {(r, s): Q(sum(cols[r][5-k]*signs[k]*cols[s][k] for k in range(6)), 2)
               for r, s in it.product(cols, repeat=2)}
    check(entries[(0, 1), (2, 3)] == 648 and sum(bool(x) for x in entries.values()) == 24,
          "ordered nonzero entry")
    check(sum(x*x for x in entries.values()) == 10077696, "leading Choi diagonal")
    check(10*10-20 == 80 and 2*(10-1) < 19 and math.comb(18,9) == 48620
          and math.comb(20,10) == 184756, "dimension counts")


def main():
    check(sys.argv[1:] in ([], ["--require-all"]), "use no arguments or --require-all")
    paths = {name:ROOT/(name+("_Solution.lean" if name in FULL else "_Lemmas.lean")) for name in PIN}
    check(set(ROOT.glob("*.lean")) == set(paths.values()), "source inventory")
    for name,path in paths.items():
        audit(name,path)
    print("reference=" + ("embedded+upstream" if REF.is_dir() else "embedded"))
    graphs()
    circle()
    entropy()
    finite_tree()
    dimension()
    print("arithmetic PASS  graph + circle + entropy + five tree laws + ordered Choi diagonal + short minor")
    if sys.argv[1:]:
        missing = [PIN[n][0] for n in PIN if n not in FULL]
        if missing:
            print("FAIL missing target " + ", ".join(missing))
            sys.exit(1)
    print("static PASS  three targets, one supporting module, compilation pending")


if __name__ == "__main__":
    try:
        main()
    except (ArithmeticError, OSError, ValueError, KeyError) as exc:
        sys.exit(f"FAIL {exc}")
