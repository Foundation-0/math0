"""Independent exact checks for the analysis dossier. No Lean elaboration."""
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
from math import comb, factorial, gcd, isqrt, prod
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parent
REF = ROOT / "refs" / "openai_math" / "lean" / "ComparatorChallenges"
EARLIER = """
FourRowPermanent AtomicGaussian DimensionTenPair FiniteCongruenceGraph
GaussianFiniteEntropy EuclideanRamseyNine GrothendieckElementaryExpansion
FormulaHitting ProjectionVolume EuclideanRamseySpherical SnakyCertificate
SnakyConditional SnakyTwentyOne ThreeStateTreeClauses ThreeStateSupercritical
HadamardCubeFiber HilbertCrouzeix CrouzeixHilbert DirectCrouzeix
PartialPermutation TraceIdealTransportSupport DimensionTenChannel
EuclideanRamseyCircle EuclideanRamseyQuadratic EuclideanRamseyTransitive
FiniteEntropySeparation MatchingEntropyBounds MatchingPSD MatchingAffineLift
BinaryMatching GroupRingDeterminant CauchyHorizonBranching EulerHarmonicJets
EulerLocalFlows ExactFourier EntangledGames AlgorithmicThinTrees MatrixRemoval
MetricEntropyDuality C1EntropyCounterexample TriangleFace MidpointLenses
TruffetCounterexample
""".split()
PREVIOUS = """
BorsukNine BallPacking BallPackingNecessity CycleCliqueRamsey CliqueFreeLog
EuclideanRamsey ErdosReciprocal HadwigerCounterexample ListHadwiger
""".split()
# Original challenge files at openai/math a2bbc6fd79ca59f967fa6599169d1e688ca75185.
# Includes the entire statement environment, even definitions outside the theorem.
CHALLENGES = {
    "KadisonRingrose": "cf483338b48e3a6cf964d8e37926c171e9c483fa7d11285e6f2f15d7d6fac8fe",
    "KadisonSimilarity": "6f8497039c46225fa8181d0f9955a116fec217d855291bfdb475a5ab326cf944",
    "LiebThirring": "008bcfc167bb1931b14682171578ab2422a7176658bafd95dafb8feb13ab8ade",
    "MarkovType": "c5be3acd0f01b53f937fe769eda54257f2f93f5aa2b6e9ea31ad93c450d4aba3",
    "CubicTorus": "afa546a51aa6cd5b5016b3728a6a09128db21f60fff3e4d8f141c57ffbde0b2c",
    "EntropyPhotonNumber": "852aaa9ae3c137dcbe311da89c8467f09bb25b592c2ebb79a3d9cd079b2dd016",
    "CoboundaryExpanders": "f87bf19c4b03c311e54fdaca962da38475f088edd51a6c9d63164eb30dafef52",
    "ForcedNavierStokesComputation": "dd177cc30a8ed9a0012d32b8ab6900681c7ec6089dc121e592883162a08f2d76",
    "FourierLLogL": "c4d23b5ee24bd446a0524df1e3af08c7ea7d293e079cc8c8d6030113bdb5ab3f",
    "IsometricImmersion": "d4763aecca7bbf58b8e16e3e1ca919bff2ad6bc9f610a03641c8361c9319cfa9",
    "BackwardIntertwiners": "e555b5537647010a358132ffb75eb9f98bf0221479bcc1d6640f18a134c87820",
    "MatchingEntropy": "5e8aacabca23f0b2852ffd7e58c1a87a8e94eec7abb8d5f354d787472d6749db",
    "CannonGeometricAction": "210b5bfe96ace15ecacccd7285095d2e2a5679c35f182257c02a9ce276190b54",
}


class Rejected(ValueError):
    """An explicit failed obligation, including under optimized execution."""


def require(condition, label):
    if not condition:
        raise Rejected(label)


def kill(label, action, *args):
    try:
        action(*args)
    except Rejected as error:
        require(str(error) == label, f"unexpected rejection: {error}")
        return 1
    raise Rejected(f"surviving mutation: {label}")


def fingerprint(data, expected):
    require(sha256(data).hexdigest() == expected, "changed source")


def check_scope(targets):
    seen = set(EARLIER + PREVIOUS)
    require(len(EARLIER) == 43 and len(PREVIOUS) == 9 and len(seen) == 52, "history")
    require(len(CHALLENGES) == 13 and seen.isdisjoint(CHALLENGES), "shortlist")
    require(seen.isdisjoint(targets), "reused stem")
    require(set(targets) <= CHALLENGES.keys(), "outside shortlist")
    require(2 <= len(targets) <= 3 and len(set(targets)) == len(targets), "target count")


def check_refs():
    if not REF.is_dir():
        print("Reference comparison skipped (optional directory absent)")
        return
    for name, expected in CHALLENGES.items():
        fingerprint((REF / (name + ".lean")).read_bytes(), expected)
    for stem in EARLIER + PREVIOUS:
        require((REF / (stem + ".lean")).is_file(), "unknown historical stem")
    for stem, name in zip(TARGETS, SIGNATURES, strict=True):
        source = lean_code((REF / (stem + ".lean")).read_text(encoding="utf-8"))
        require(signature_matches(source, name), "reference theorem missing")
    print("Matched all 13 challenge files byte for byte")


def lean_code(raw):
    # Preserve line layout. Hide comments, including nested comments, and
    # ordinary strings before looking for commands and placeholders.
    output = []
    i = depth = 0
    quoted = False
    while i < len(raw):
        pair = raw[i:i + 2]
        ch = raw[i]
        if not quoted and pair == "/-":
            depth += 1
            output.append("  ")
            i += 2
        elif depth and pair == "-/":
            depth -= 1
            output.append("  ")
            i += 2
        elif depth:
            output.append("\n" if ch == "\n" else " ")
            i += 1
        elif not quoted and pair == "--":
            j = raw.find("\n", i)
            i = len(raw) if j < 0 else j
        elif quoted and ch == "\\":
            i += 2
            output.append("  ")
        else:
            if ch == '"':
                quoted = not quoted
                output.append(" ")
            else:
                output.append(" " if quoted and ch != "\n" else ch)
            i += 1
    require(not depth and not quoted, "unterminated lexical region")
    return "".join(output)


def hygiene(source):
    code = lean_code(source)
    blocked = r"\b(sorry|sorryAx|admit|axiom|axioms|unsafe|native_decide|run_tac|run_cmd|implemented_by|extern|elab|macro|opaque|postulate|mkSorry)\b|\bexact\?"
    require(not re.search(blocked, code), "forbidden Lean code")
    require(not re.search(r"\bimport\s+(?:all\s+)?ComparatorChallenges\b", code),
            "challenge import")
    return code


def dependencies(code, local):
    # Restrict the packet to one ordinary import per line. Fail closed on
    # additional modifiers, multiple commands and continuation syntax.
    result = set()
    for line in code.splitlines():
        if re.search(r"\bimport\b", line):
            match = re.fullmatch(r"\s*(?:public\s+)?import\s+([\w.]+)\s*", line)
            require(match is not None, "unrecognized import")
            dep = match[1]
            if dep != "Mathlib" and not dep.startswith("Mathlib."):
                require(dep in local, "nonlocal dependency")
                result.add(dep)
    return result


def signature_matches(code, name):
    matches = list(re.finditer(r"\btheorem\s+" + re.escape(name) + r"(?![\w'])", code))
    if not matches:
        return False
    require(len(matches) == 1, "duplicate target")
    # The flow statement itself contains a let binding with := .
    text = " ".join(code[matches[0].start():].split())
    head, separator, _ = text.partition(":= by")
    require(separator and sha256(head.rstrip().encode()).hexdigest() == SIGNATURES[name],
            "changed target signature")
    return True


def test_guards(targets):
    count = kill("reused stem", check_scope, [targets[0], "MatchingEntropyBounds"])
    count += kill("reused stem", check_scope, [targets[0], "BallPacking"])
    count += kill("target count", check_scope, [targets[0]] * 2)
    count += kill("changed source", fingerprint, b"x", sha256(b"y").hexdigest())
    sample = "/- /- sorry -/ axiom -/\n-- sorry\ntheorem test : True := by\n  trivial\n"
    hygiene(sample)
    for mutation in ["sorry", "axiom added : False", "admit", "exact sorryAx True true",
                     "native_decide", "run_tac pure ()", "exact?"]:
        count += kill("forbidden Lean code", hygiene, sample.replace("trivial", mutation))
    count += kill("unterminated lexical region", hygiene, sample + "/-")
    count += kill("challenge import", hygiene, "import ComparatorChallenges.Example\n" + sample)
    count += kill("challenge import", hygiene, "public import all ComparatorChallenges.X")
    count += kill("nonlocal dependency", dependencies, "public import\tExternal.Proof", {})
    count += kill("unrecognized import", dependencies, "import Mathlib External.Proof", {})
    for name in SIGNATURES:
        count += kill("changed target signature", signature_matches,
                      "theorem "+name+" (p : True) : True := by trivial", name)
    return count


# Natural codes for the nested products, lists and options in inputCode.
def pair(x, y):
    return y*y+x if x < y else x*(x+1)+y


def unpair(value):
    top = isqrt(value)
    offset = value-top*top
    return (offset, top) if offset < top else (top, offset-top)


def encode_list(seq):
    result = 0
    for head in reversed(seq):
        result = 1 + pair(head, result)
    return result


def decode_list(value):
    while value:
        head, tail = unpair(value-1)
        require(tail < value, "nondecreasing list code")
        yield head
        value = tail


def encode_input(states, symbols, initial, blank, rows, word):
    def entry(act):
        if act is None:
            return 0
        state, write, move = act
        return 1 + pair(state, pair(write, move))
    data = encode_list([encode_list(list(map(entry, row))) for row in rows])
    for tag in (blank, initial, symbols, states):
        data = pair(tag, data)
    return pair(data, encode_list(word))


def decode_input(value):
    data, letters = unpair(value)
    states, data = unpair(data)
    symbols, data = unpair(data)
    initial, data = unpair(data)
    blank, data = unpair(data)
    require(initial <= states and blank <= symbols, "initial data")
    word = tuple(decode_list(letters))
    require(all(x <= symbols for x in word), "input letter")
    rows = []
    for code in decode_list(data):
        row = []
        for opt in decode_list(code):
            if not opt:
                row.append(None)
                continue
            state, rest = unpair(opt-1)
            write, direction = unpair(rest)
            require(state <= states and write <= symbols, "transition range")
            require(direction < 3, "direction code")
            row.append((state, write, direction))
        require(len(row) == symbols+1, "symbol count")
        rows.append(tuple(row))
    require(len(rows) == states+1, "state count")
    return states, symbols, initial, blank, tuple(rows), word


def coded_signal(value, precision, moves=(0, -1, 1)):
    try:
        _, _, initial, blank, rows, word = decode_input(value)
    except Rejected:
        return Q(0)
    table = [[None if a is None else (a[0], a[1], moves[a[2]]) for a in row]
             for row in rows]
    n = window_stop(table, word, precision, initial, blank)
    return Q(0) if n is None else dyadic(n+1)


def code_tests():
    # These four inputCode values were evaluated in the pinned Lean environment.
    machine = (1, 1, 1, 1, ((None, (0, 1, 2)), ((0, 0, 1), (0, 0, 1))))
    reference = int(
        "25725636033370024878318106861394520469077219580774379322688266920489510827551168677355669781"
        "00451473830382770148933485794193779073263084585277994872611153020028001249618177327779983720"
        "66022236234603444446481431252529925159433435710038664158146903223440831670445012284095056916"
        "94795820154127217329599645484192597018501767173302065650083949223118897541215480762500030")
    for data, code, expected in (
            ((*machine, ()), reference, dyadic(3)),
            ((*machine, (0,)), reference+1, dyadic(3)),
            ((0,0,0,0,((None,),),()), 1853020231898562, dyadic(1)),
            ((0,0,0,0,(((0,0,0),),),()), 442779263776840698969729801331965122, Q(0))):
        require(encode_input(*data) == code and decode_input(code) == data, "reference input")
        require(coded_signal(code, 4) == expected, "reference signal")
    # Vary initial state and blank separately, including revisits and stationary moves.
    checked = 0
    for start, blank, word in product(range(2), range(2), ((), (0,), (1,), (0,1))):
        data = (1, 1, start, blank, machine[4], word)
        code = encode_input(*data)
        require(decode_input(code) == data, "input round trip")
        for budget in range(5):
            stop = first_stop(((None, (0,1,1)), ((0,0,-1), (0,0,-1))),
                              word, budget, start, blank)
            expected = Q(0) if stop is None else dyadic(stop+1)
            require(coded_signal(code, budget) == expected, "coded execution")
            checked += 1
    invalid = [
        ("initial data", 1, 0, ((None,),), ()),
        ("initial data", 0, 1, ((None,),), ()),
        ("state count", 0, 0, (), ()),
        ("state count", 0, 0, ((None,), (None,)), ()),
        ("symbol count", 0, 0, ((),), ()),
        ("symbol count", 0, 0, ((None,None),), ()),
        ("transition range", 0, 0, (((1,0,0),),), ()),
        ("transition range", 0, 0, (((0,1,0),),), ()),
        ("direction code", 0, 0, (((0,0,3),),), ()),
        ("input letter", 0, 0, ((None,),), (1,)),
    ]
    count = 0
    for label, initial, blank, rows, word in invalid:
        value = encode_input(0, 0, initial, blank, rows, word)
        count += kill(label, decode_input, value)
        require(coded_signal(value, 9) == 0, "invalid input default")
    count += kill("signal error", bounded_signal, 2, 4, coded_signal(reference, 4, (0,0,1)))
    return checked, count


def signed_code(z):
    return 2*z if z >= 0 else -2*z-1


def raw_rational(q):
    return pair(signed_code(q.numerator), q.denominator)


def rational_at(code):
    a, b = unpair(code)
    num = -(a+1)//2 if a % 2 else a//2
    require(b > 0, "zero denominator")
    require(gcd(num, b) == 1, "unreduced fraction")
    return Q(num, b)


def rank_fixture(dense, q, raw, index):
    require(raw_rational(q) == raw, "raw oracle code")
    require(dense[q] == index, "dense rational index")


def rational_code_tests():
    # Independently enumerate the bounded square of reduced signed fractions
    # and compare to the prefix count of valid raw codes in the same square.
    square = 64
    ordered = sorted({Q(n, d) for n in range(-square//2, square//2)
                      for d in range(1, square)}, key=raw_rational)
    dense = dict(zip(ordered, range(len(ordered)), strict=True))
    rank = 0
    for code in range(square*square):
        numerator, denominator = unpair(code)
        require(pair(numerator, denominator) == code, "pair inverse")
        if denominator and gcd((numerator+1)//2, denominator) == 1:
            q = rational_at(code)
            require(ordered[rank] == q and raw_rational(q) == code, "rational prefix")
            rank += 1
    require(rank == len(ordered), "rational cardinality")
    # Raw and dense values from the two different Encodable instances.
    for q, raw, idx in ((Q(0),1,0), (Q(1),7,3), (Q(-1),3,1), (Q(1,2),8,4),
                        (Q(-1,3),10,5), (Q(2,3),23,12), (Q(-3,2),32,18), (Q(5,8),118,69)):
        rank_fixture(dense, q, raw, idx)
    count = kill("dense rational index", rank_fixture, dense, Q(1,2), 8, 8)
    count += kill("raw oracle code", rank_fixture, dense, Q(-1), 7, 1)
    count += kill("zero denominator", rational_at, pair(3,0))
    count += kill("unreduced fraction", rational_at, pair(4,2))
    return rank, count


# Two-way tapes. A table entry is absent (halt) or (state, symbol, signed move).
def first_stop(table, word, budget, initial=0, blank=0):
    cells = dict(enumerate(word))
    state, head = initial, 0
    for n in range(budget + 1):
        step = table[state][cells.get(head, blank)]
        if step is None:
            return n
        state, cells[head], delta = step
        head += delta
    return None


def window_stop(table, word, budget, initial=0, blank=0):
    # The head stays in the central slot. Shift the entire window on each move.
    pad = budget + 1
    line = [blank] * pad + list(word) + [blank] * pad
    control = initial
    for left in range(pad, 0, -1):
        action = table[control][line[pad]]
        if action is None:
            return pad - left
        control, written, direction = action
        line[pad] = written
        if direction < 0:
            line = [blank] + line[:-1]
        if direction > 0:
            line = line[1:] + [blank]
    return None


def dyadic(n):
    return Q(1, 1 << n)


def hit(x, left=-1, right=2):
    return all(left < v < right for v in x)


def test_observer(h, sign=1, strict=hit):
    require(0 <= h <= Q(1, 2), "signal range")
    # At angle pi/2+h, enclose all coordinates using alternating series.
    # The upper bound on cosine must be strictly below one for every h>0.
    s = (h - h**3/6, h - h**3/6 + h**5/120)
    c = (1 - h*h/2, 1 - h*h/2 + h**4/24)
    for sine, cosine in product(s, c):
        point = (2 - sign * 2 * sine, 2 * cosine, 0)
        require(strict(point) == (h > 0), "open observer")
        if h > 0:
            require(2 - point[0] >= h and 2 - point[1] >= h*h/2, "observer margins")
    # Rational parametrization of the first quarter of the circle.
    if h == 0:
        for k in range(65):
            u = Q(k, 64)
            point = (4/(1+u*u), 4*u/(1+u*u), 0)
            require(not strict(point), "first quadrant")


def bounded_signal(halt, precision, answer):
    real = Q(0) if halt is None else dyadic(halt + 1)
    require(abs(real - answer) <= dyadic(precision), "signal error")
    if halt is None or halt > precision:
        require(answer == 0 and real <= dyadic(precision + 2), "unseen stop")
    else:
        require(real == answer, "seen stop")


def tape_tests():
    # Exhaust every one-state binary transition table with all moves, including
    # absence of a transition. Compare sparse tape and shifting window semantics.
    actions = (None, *product([0], range(2), (-1, 0, 1)))
    examined = 0
    for row in product(actions, repeat=2):
        for length in range(5):
            for word in product(range(2), repeat=length):
                for budget in (0, 1, 3, 9):
                    a = first_stop([row], word, budget)
                    b = window_stop([row], word, budget)
                    require(a == b, "tape semantics")
                    examined += 1
    # Store at -1, return through the initial cell, then require the stored bit.
    probe = [((1, 0, -1), None), ((2, 1, 1), None),
             ((3, 0, -1), None), ((3, 0, 0), None)]
    require(first_stop(probe, (), 3) == 3, "negative cell")
    require(first_stop(probe, (1,), 0) == 0, "initial halt")
    for n in [None, *range(24), 64, 127, 256]:
        table = ([((0, 0, 1),)] if n is None
                 else [((i + 1, 0, i % 3 - 1),) for i in range(n)] + [(None,)])
        h = Q(0) if n is None else dyadic(n + 1)
        test_observer(h)
        for budget in (0, 1, 4, 8, 16, 62, 63, 64, 126, 127, 255, 256):
            result = window_stop(table, (), budget)
            bounded_signal(n, budget, Q(0) if result is None else dyadic(result + 1))
    count = kill("open observer", test_observer, Q(1, 2), -1)
    count += kill("open observer", test_observer, Q(0), 1,
                  lambda x: all(-1 <= v <= 2 for v in x))
    count += kill("signal error", bounded_signal, 0, 3, Q(0))
    count += kill("unseen stop", bounded_signal, 8, 7, dyadic(9))
    count += kill("seen stop", bounded_signal, 8, 8, Q(0))
    return examined, count


# Check flat-step derivatives using a closed coefficient formula from the
# expansion exp(q^2 h/(1+q h)). The recurrence is a separate consistency test.


def flat_poly(n):
    if not n:
        return {0: 1}
    return {n + k: (-1) ** (n - k) * comb(n - 1, k - 1) *
            (factorial(n) // factorial(k)) for k in range(1, n + 1)}


def flat_identity(n, candidate):
    p = flat_poly(n)
    for j in range(2 * n + 3):
        expected = p.get(j - 2, 0) - (j - 1) * p.get(j - 1, 0)
        require(candidate.get(j, 0) == expected, "flat recurrence")


def enclose_exp_neg(q, bits):
    # Bound exp(q) by its positive Taylor sum and a geometric majorant.
    # For large q, the linear term in exp(q/bits) suffices.
    require(q >= 0 and bits > 0, "exponential domain")
    q = Q(q)
    if q >= bits:
        return Q(0), dyadic(bits)
    term = total = Q(1)
    degree = 0
    while True:
        degree += 1
        term = term * q / degree
        total += term
        ratio = q / (degree + 2)
        if ratio < 1:
            rem = term * q / (degree + 1) / (1 - ratio)
            lo, hi = 1 / (total + rem), 1 / total
            if hi - lo <= dyadic(bits):
                return lo, hi


def exp_sandwich(q, bits, j, invert=True):
    require(j > abs(q), "positive exponential bases")
    low = (1+q/j)**j
    high = (1-q/j)**(-j if invert else j)
    a,b = enclose_exp_neg(abs(q), 80)
    if q > 0:
        a,b = 1/b,1/a
    require(0 < low <= a <= b <= high, "exponential sandwich")
    return high-low <= dyadic(bits)


def machin_interval():
    # tan(4 atan(1/5) - atan(1/239)) = 1 in the first quadrant.
    x,y = Q(1,5), Q(1,239)
    tangent = x
    for _ in range(2):
        tangent = 2*tangent/(1-tangent*tangent)
    require((tangent-y)/(1+tangent*y) == 1 and 4*x < 1, "arctangent identity")
    def arc(u):
        low = sum((-1)**j*u**(2*j+1)/(2*j+1) for j in range(20))
        return low,low+u**41/41
    a,b = arc(x)
    c,d = arc(y)
    return 16*a-4*d,16*b-4*c


def pi_partial(n, scale=4):
    size = 2 << n
    low = sum(Q(scale*(-1)**k,2*k+1) for k in range(size))
    high = low+Q(scale,2*size+1)
    a,b = machin_interval()
    require(low <= a <= b <= high, "pi enclosure")
    require(high-low <= dyadic(n), "pi precision")


def constant_tests():
    for q in map(Q, (-5,-2,-1,Q(-1,1000),0,Q(1,3),1,2)):
        for n in (0,3,5):
            j = abs(q.numerator)//q.denominator+1
            while not exp_sandwich(q,n,j):
                j *= 2
                require(j <= 4096, "exponential test budget")
    for n in range(11):
        pi_partial(n)
    count = kill("positive exponential bases", exp_sandwich, Q(2), 3, 2)
    count += kill("exponential sandwich", exp_sandwich, Q(1), 3, 16, False)
    count += kill("pi enclosure", pi_partial, 5, 2)
    return count


def derivative_bounds(n):
    # E^(i) bounded by sum |P_ij| j! from q^j <= j! exp(q).
    # F D = E, D >= 1/9 everywhere, 0 <= F <= 1.
    bounds = [sum(abs(c) * factorial(j) for j, c in flat_poly(i).items())
              for i in range(n + 1)]
    quotient = [1]
    for i in range(1, n + 1):
        rest = sum(comb(i, k) * 2 * bounds[k] * quotient[i - k]
                   for k in range(1, i + 1))
        quotient.append(9 * (bounds[i] + rest))
    return bounds, quotient


def middle_series(order):
    # At t=1/2 the common exp(-2) cancels. Compute F by formal division.
    num = [Q(sum(c * (2 ** j) for j, c in flat_poly(i).items()), factorial(i))
           for i in range(order + 1)]
    den = [v * (1 + (-1) ** i) for i, v in enumerate(num)]
    out = []
    for i, v in enumerate(num):
        out.append((v - sum(den[j] * out[i-j] for j in range(1, i+1))) / den[0])
    return out


def logistic(coeff):
    # F'=F(1-F)(t^-2+(1-t)^-2). Multiply through by (1/4-h^2)^2.
    get = lambda i: coeff[i] if 0 <= i < len(coeff) else Q(0)
    def variance(i):
        return get(i) - sum(get(k) * get(i-k) for k in range(i+1))
    for i in range(len(coeff) - 1):
        lhs = (i+1)*get(i+1)/16 - (i-1)*get(i-1)/2 + (i-3)*get(i-3)
        rhs = variance(i)/2 + 2*variance(i-2)
        require(lhs == rhs, "pulse differential equation")


def profile_tests():
    for n in range(25):
        flat_identity(n, flat_poly(n+1))
    coeff = middle_series(20)
    require(coeff[:4] == [Q(1, 2), 2, 0, Q(-8, 3)], "middle values")
    logistic(coeff)
    _, bound = derivative_bounds(20)
    for n, c in enumerate(coeff):
        require(n == 0 or n % 2 or c == 0, "reflection")
        require(abs(c) * factorial(n) <= bound[n], "step bound")
    for q in (Q(0), Q(1, 2), Q(1), Q(2), Q(3), Q(13, 3), Q(32), Q(10**30)):
        lo, hi = enclose_exp_neg(q, 48)
        require(0 <= lo <= hi <= 1 and hi-lo <= dyadic(48), "exponential enclosure")
        l, u = enclose_exp_neg(q/2, 64)
        require(max(l*l, lo) <= min(u*u, hi), "doubling")
        if q <= 2:
            require(lo > Q(1, 9), "step denominator")
    changed = flat_poly(6)
    changed[7] *= -1
    count = kill("flat recurrence", flat_identity, 5, changed)
    coeff[3] = -coeff[3]
    count += kill("pulse differential equation", logistic, coeff)
    count += kill("exponential domain", enclose_exp_neg, Q(-1), 8)
    return count


# Polynomial differential algebra with independent radial and angular jets.
# A monomial is a sorted tuple of factors, so commutation is built into
# multiplication but the radial derivative and its factors must be derived.
class Poly(dict):
    def __init__(self, arg=0):
        if isinstance(arg, str):
            arg = {(arg,): 1}
        elif isinstance(arg, int):
            arg = {(): arg}
        super().__init__((m, c) for m, c in arg.items() if c)

    def __add__(self, other):
        result = dict(self)
        for m, c in Poly(other).items():
            result[m] = result.get(m, 0) + c
        return Poly(result)

    __radd__ = __add__

    def __mul__(self, other):
        result = {}
        for m, a in self.items():
            for n, b in Poly(other).items():
                key = tuple(sorted(m + n))
                result[key] = result.get(key, 0) + a*b
        return Poly(result)

    __rmul__ = __mul__

    def __neg__(self):
        return self * -1

    def __sub__(self, other):
        return self + (-other)

    def diff(self, axis):
        result = {}
        for m, a in self.items():
            for k, sym in enumerate(m):
                if sym == axis:
                    extra, factor = (), 1
                elif axis != "t" and sym.startswith("c"):
                    extra, factor = (axis, "c" + str(int(sym[1:])+1)), 2
                elif axis == "t" and sym.startswith("w"):
                    extra, factor = ("w" + str(int(sym[1:])+1),), 1
                else:
                    continue
                term = tuple(sorted(m[:k] + m[k+1:] + extra))
                result[term] = result.get(term, 0) + a*factor
        return Poly(result)

    def bound(self, estimates):
        value = 0
        for m, a in self.items():
            term = abs(a)
            for sym in m:
                term *= estimates[sym]
            value += term
        return value


def contraction(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def atomic_derivative(p, axis, reflection=-1, radial=-2, reciprocal=-1):
    # A,B,C are the inverse-power atoms at t, 1-t and 5-q.
    # R is the inverse of A0+B0. Constants are kept algebraically free.
    def rule(symbol):
        if symbol == axis:
            return Poly(1)
        if symbol == "R" and axis == "t":
            return reciprocal*Poly("R")*Poly("R")*(Poly("A2")-Poly("B2"))
        if symbol[0] in "ABC":
            tag, n = symbol[0], int(symbol[1:])
            base = Poly(tag+str(n+2))-n*Poly(tag+str(n+1))
            if axis == "t" and tag in "AB":
                return base if tag == "A" else reflection*base
            if axis != "t" and tag == "C":
                return radial*Poly(axis)*base
        return Poly()
    result = {}
    for word, c in p.items():
        for i, symbol in enumerate(word):
            for extra, b in rule(symbol).items():
                term = tuple(sorted(word[:i]+word[i+1:]+extra))
                result[term] = result.get(term,0) + c*b
    return Poly(result)


def atom_tests(reflection=-1, radial=-2, reciprocal=-1):
    # Recover the same derivatives independently from the closed polynomial
    # coefficients and the Leibniz recurrence for the quotient F*D = E.
    def flat(tag,n):
        return Poly({(tag+str(j),):c for j,c in flat_poly(n).items()})
    def derive(p,d):
        return atomic_derivative(p,d,reflection,radial,reciprocal)
    denom, quotient = [], []
    for n in range(9):
        denom.append(flat("A",n)+(-1)**n*flat("B",n))
        rest = sum(comb(n,j)*denom[j]*quotient[n-j] for j in range(1,n+1))
        quotient.append(Poly("R")*(flat("A",n)-rest))
        if n:
            require(derive(denom[-2],"t") == denom[-1], "reflected derivative")
            require(derive(quotient[-2],"t") == quotient[-1], "reciprocal derivative")
            for d in "xyz":
                require(derive(flat("C",n-1),d) == -2*Poly(d)*flat("C",n),
                        "radial derivative")
    speed = Poly("H")*quotient[1]
    cutoff = Poly("E")*Poly("C0")
    velocity = [-speed*cutoff*Poly("y"),speed*cutoff*Poly("x"),Poly()]
    require(not sum(derive(v,d) for v,d in zip(velocity,"xyz")), "atom divergence")
    for v in velocity:
        for a,b in product("txyz",repeat=2):
            require(derive(derive(v,a),b) == derive(derive(v,b),a), "atom commutation")
    return len(quotient)-1


def cube_integral(poly):
    result = Q(0)
    for word, coefficient in poly.items():
        require(set(word) <= set("xyz"), "cube variable")
        value = Q(coefficient)
        for axis in "xyz":
            n = word.count(axis)
            value *= Q(2,n+1) if n % 2 == 0 else 0
        result += value
    return result


def parts_tests(transport=1, pressure=1, diffusion=1):
    # Polynomial tests on the cube. The stream function gives a solenoidal
    # difference vanishing on every face. Test cancellation only after summing.
    for axes in ("xyz","yzx","zxy"):
        a,b,c = axes
        x,y,z = map(Poly,axes)
        f,g,h = Poly(1)-x*x, Poly(1)-y*y, Poly(1)-z*z
        stream = f*f*g*g*h
        v = (stream.diff(b),-stream.diff(a),Poly())
        u = (x+2*y,2*x-y,Poly())
        p = x*y+17
        require(not sum(q.diff(i) for q,i in zip(v,axes)), "solenoidal difference")
        require(not sum(q.diff(i) for q,i in zip(u,axes)), "solenoidal transport")
        k = [cube_integral(sum(w*w.diff(i)*ui for w in v)) for i,ui in zip(axes,u)]
        l = [cube_integral(w*p.diff(i)) for i,w in zip(axes,v)]
        require(k[0] and k[0]+transport*k[1]+k[2] == 0, "transport pairing")
        require(l[0] and l[0]+pressure*l[1]+l[2] == 0, "pressure pairing")
        visc = cube_integral(sum(w*w.diff(i).diff(i) for i in axes for w in v))
        diss = cube_integral(sum(w.diff(i)*w.diff(i) for i in axes for w in v))
        require(diss > 0 and visc+diffusion*diss == 0, "diffusion pairing")


def rotation_tests():
    # Rotate arbitrary centered labels, including points off the equatorial plane.
    cases = 0
    for u in [Q(i, 8) for i in range(-16, 17)]:
        co, si = (1-u*u)/(1+u*u), 2*u/(1+u*u)
        dc, ds = -4*u/(1+u*u)**2, 2*(1-u*u)/(1+u*u)**2
        speed = 2/(1+u*u)
        for a, b, z in product((-3, 0, 2), (-1, 0, 2), (0, 1)):
            x, y = co*a-si*b, si*a+co*b
            require(x*x+y*y+z*z == a*a+b*b+z*z, "radius")
            require((dc*a-ds*b, ds*a+dc*b) == (-speed*y, speed*x), "angular derivative")
            cases += 1
    return cases


def field_identities(lap_coeff=10, direction=-1, viscosity_sign=-1):
    x, y, z, c, cp, cpp, w, dw, nu = map(Poly, ("x","y","z","c0","c1","c2","w0","w1","nu"))
    q = x*x + y*y + z*z
    tangent = (-y, x, Poly())
    u = [w*c*v for v in tangent]
    axes = "xyz"
    require(not sum(v.diff(a) for v, a in zip(u, axes)), "divergence")
    curl = [u[(i+2)%3].diff(axes[(i+1)%3]) - u[(i+1)%3].diff(axes[(i+2)%3])
            for i in range(3)]
    require(curl == [-2*w*x*z*cp, -2*w*y*z*cp, 2*w*(c+(x*x+y*y)*cp)], "curl")
    fields = list(u)
    for v, r, perp in zip(u, (x, y, Poly()), tangent):
        adv = contraction(u, [v.diff(a) for a in axes])
        lap = sum(v.diff(a).diff(a) for a in axes)
        require(adv == direction*w*w*c*c*r, "centripetal")
        require(lap == w*(4*q*cpp+lap_coeff*cp)*perp, "vector Laplacian")
        f0 = dw*c*perp + adv
        f1 = viscosity_sign*lap
        require(v.diff("t")+adv == nu*lap+f0+nu*f1, "viscous cancellation")
        fields.extend([f0, f1])
    # Keep the support argument explicit. Every term has a time factor and
    # a radial factor, even after differentiating in mixed coordinate orders.
    mixed = 0
    eb, fb = derivative_bounds(6)
    estimates = {a: 3 for a in axes}
    for j in range(6):
        estimates["c"+str(j)] = 3*eb[j]
        estimates["w"+str(j)] = 3*fb[j+1]
    for field in fields:
        for order in range(4):
            for indices in product("txyz", repeat=order):
                forward = reverse = field
                for i in indices:
                    forward = forward.diff(i)
                for i in reversed(indices):
                    reverse = reverse.diff(i)
                require(forward == reverse, "mixed derivatives")
                require(all(any(s.startswith("w") for s in m) and
                            any(s.startswith("c") for s in m) for m in forward), "support")
                require((forward.bound(estimates) > 0) == bool(forward), "integer bound")
                mixed += 1
    return mixed


def affine_budget(n, shift, bound):
    require(bound * dyadic(n+shift) <= dyadic(n), "oracle budget")


def jets_and_oracle():
    # c(q)=exp(1-1/(5-q)). Taylor coefficients at q=4 satisfy
    # (1-h)^2 c'(4+h) = -c(4+h), c(4)=1.
    jet = [Q((-1)**n * sum(flat_poly(n).values()), factorial(n)) for n in range(19)]
    require(jet[:3] == [1, -1, Q(-1, 2)], "radial values")
    for n in range(18):
        require((n+1)*jet[n+1] + (1-2*n)*jet[n] +
                ((n-1)*jet[n-1] if n else 0) == 0, "radial jet")
    cases = 0
    for nu in (dyadic(32), Q(1, 3), Q(1), Q(193, 2)):
        for err0, b1, n in product((-1, 1), (0, 1, 345), (0, 5, 97)):
            # Including negative zeroth name values for a positive viscosity.
            first = rational_at(raw_rational(nu+err0))
            cap = 1 + abs(first)
            require(cap >= nu, "oracle cap")
            K = -(-cap.numerator // cap.denominator)
            budget = 2+b1+K
            # Check both the direct linear precision shift and a shorter one.
            for shift in (budget, (budget-1).bit_length()):
                affine_budget(n, shift, budget)
                eta = dyadic(n+shift)
                for a, b, d, sign in product((-1, 1), repeat=4):
                    v0, v1 = Q(-3, 2), sign*b1
                    requested = rational_at(raw_rational(nu+b*eta))
                    approximate = v0+a*eta+requested*(v1+d*eta)
                    require(abs(approximate - (v0+nu*v1)) <= dyadic(n), "oracle error")
                    cases += 1
    return cases


def energy_test(factor=3):
    # Test the sharp coordinatewise bound |v^T M v| <= 3 max|M_ij| |v|^2.
    # Test every sign vertex, including nonsymmetric matrices.
    for v in product((-1, 0, 1), repeat=3):
        norm2 = contraction(v, v)
        for signs in product((-1, 1), repeat=9):
            contracted = sum(signs[3*i+j]*v[i]*v[j] for i in range(3) for j in range(3))
            require(abs(contracted) <= factor*norm2, "energy factor")


def absorption_test(divisor=4, dimension=3):
    # Sharp first Young inequality when y-d = -a*z/(2*nu).
    total = 0
    for nu in (dyadic(24), Q(1,2), Q(1), Q(101,3)):
        for a,b,z,d in product(map(Q,(-1,0,1)), repeat=4):
            for delta in (-a*z/(2*nu), Q(-7,3), Q(0), Q(5,2)):
                y = d+delta
                bound = (a*a/(divisor*nu)+1)*z*z+d*d*(a-b)**2+nu*delta**2
                gap = bound + z*(a*y-b*d)
                require(gap >= 0, "Young inequality")
                require(gap == (a*z+2*nu*delta)**2/(4*nu) +
                        ((z+d*(a-b))**2+z*z+d*d*(a-b)**2)/2, "Young identity")
                total += 1
        # u=(1,1,1), U=0, grad U=0. A local test of the matrix bound,
        # which itself does not assume the two gradients are trace free.
        du = -1/(2*nu)
        require(-9*du <= dimension*(1/(4*nu)+1)*3+9*nu*du**2, "component count")
    return total


def polynomial_loss(padding=2):
    # Exact finite perturbations of the monomial evaluator. The atom
    # bounds are deliberately saturated, including repeated occurrences.
    tests = 0
    for orders in ((),(0,),(0,)*9,(0,1,2,3),(4,8,12),(1,3,1,5,1)):
        bounds = [n+factorial(n)+10 for n in orders]
        size = prod(b+padding for b in bounds)
        for n in (0,2,53):
            eps = dyadic(n)
            for signs in product((1,-1),repeat=len(orders)):
                exact = prod(bounds)
                approx = prod(b+s*eps for b,s in zip(bounds,signs))
                require(exact <= size, "monomial bound")
                require(abs(approx-exact) <= size*eps, "monomial error")
                tests += 1
        # Multiplying the input tolerance by the size is absorbed by
        # this many additional bits, without constructing 2^size.
        require(0 <= (size-1).bit_length() <= size, "polynomial precision")
    require(sum(()) == 0 and prod(()) == 1, "empty sum and product")
    return tests


def atom_precision(shift=10, offset=1):
    cases = 0
    for n in (0,1,9,63):
        for a,b in ((Q(0),Q(1,9)),(Q(1,18),Q(1,18)),(Q(1,3),Q(0)),(Q(1),Q(1))):
            for i,j in product((-1,1),repeat=2):
                perturbed = a+b+(i+j)*dyadic(n+shift)
                require(perturbed >= Q(1,18), "inverse floor")
                require(abs(1/perturbed-1/(a+b)) <= dyadic(n), "inverse accuracy")
                require(abs(Q(i,2)+j)*dyadic(n+offset) <= dyadic(n), "angle accuracy")
                cases += 1
    for s in (dyadic(32),Q(1,2),Q(1),Q(7,3),Q(19)):
        for order in (0,1,2,11,50):
            p = (1/s)**order
            k = p.numerator
            require(0 < p <= k and (k-1).bit_length() <= k, "power precision")
    return cases


def field_mutations():
    n = kill("vector Laplacian", field_identities, 8)
    n += kill("centripetal", field_identities, 10, 1)
    n += kill("viscous cancellation", field_identities, 10, -1, 1)
    n += kill("energy factor", energy_test, 2)
    n += kill("oracle budget", affine_budget, 5, 3, 9)
    n += kill("reflected derivative", atom_tests, 1)
    n += kill("radial derivative", atom_tests, -1, 2)
    n += kill("reciprocal derivative", atom_tests, -1, -2, 1)
    n += kill("transport pairing", parts_tests, 0)
    n += kill("pressure pairing", parts_tests, 1, -1)
    n += kill("diffusion pairing", parts_tests, 1, 1, -1)
    n += kill("Young inequality", absorption_test, 5)
    n += kill("component count", absorption_test, 4, 2)
    n += kill("monomial error", polynomial_loss, 0)
    n += kill("inverse accuracy", atom_precision, 7)
    n += kill("angle accuracy", atom_precision, 10, 0)
    return n


# Perfect matchings as exact covers of labeled vertices. Parallel edges have
# separate column indices. Restrictions to tight odd cuts give exposed faces.
def covers(n, edges, remaining=None):
    if remaining is None:
        require(n > 0 and n % 2 == 0, "vertex count")
        require(all(0 <= a < n and 0 <= b < n and a != b for a, b in edges), "loop")
        remaining = (1 << n) - 1
    if not remaining:
        yield frozenset()
        return
    pivot = remaining & -remaining
    for i, (a, b) in enumerate(edges):
        pair = (1 << a) | (1 << b)
        if pivot & pair and (pair & remaining) == pair:
            for rest in covers(n, edges, remaining ^ pair):
                yield rest | {i}


def cut(edges, mask):
    return tuple(((mask >> i) ^ (mask >> j)) & 1 for i, j in edges)


def basis(rows):
    pivots = {}
    for row in rows:
        r = list(map(Q, row))
        for j, old in pivots.items():
            if r[j]:
                r = [v-r[j]*w for v, w in zip(r, old)]
        j = next((i for i, v in enumerate(r) if v), None)
        if j is not None:
            pivots[j] = [v/r[j] for v in r]
    return list(pivots.values())


def inverse(a):
    n = len(a)
    b = [row + [Q(i == j) for j in range(n)] for i, row in enumerate(a)]
    for i in range(n):
        require(b[i][i] > 0, "positive pivot")
        b[i] = [v/b[i][i] for v in b[i]]
        for j in range(n):
            if i != j:
                b[j] = [v-b[j][i]*w for v, w in zip(b[j], b[i])]
    require(all(row[:n] == [int(i == j) for j in range(n)] for i, row in enumerate(b)),
            "matrix inverse")
    return [row[n:] for row in b]


def ln_base(z):
    # 1 <= z <= 2, ln(z) = 2 atanh((z-1)/(z+1)).
    require(1 <= z <= 2, "log reduction")
    t = Q(z-1, z+1)
    s = sum(2*t**k/k for k in range(1, 32, 2))
    return s, s+2*t**33/(33*(1-t*t))


def entropy_bracket(values):
    low = high = Q(0)
    a, b = ln_base(2)
    memo = {}
    for p in values:
        require(0 <= p <= 1, "probability")
        if p == 0:
            continue
        if p not in memo:
            u = 1/Q(p)
            count = 0
            while u >= 2:
                count += 1
                u /= 2
            l, r = ln_base(u)
            memo[p] = (l+count*a, r+count*b)
        l, r = memo[p]
        low += p*l
        high += p*r
    return low, high


def laminar_bounds(family, size):
    require(all(0 < s < (1 << size) for s in family), "laminar ground set")
    require(all(not (a&b and a&~b and b&~a) for a,b in product(family, repeat=2)),
            "crossing family")
    require(len(set(family)) == len(family) <= 2*size, "laminar cardinality")
    for ground in range(1, 1 << size):
        count = sum(not (s & ~ground) for s in family)
        require(count + 1 <= 2*ground.bit_count(), "laminar restriction")
    if all(s.bit_count() % 2 for s in family):
        require(2*len(family) <= 3*size-1 or not size, "odd hierarchy")


def tutte_support(n, edges, y):
    # Forget parallel multiplicities only for adjacency. Charge all original
    # edge labels when computing the odd component boundary mass.
    neighbors = [set() for _ in range(n)]
    for (a,b), value in zip(edges, y, strict=True):
        if value:
            neighbors[a].add(b)
            neighbors[b].add(a)
    for deleted in range(1 << n):
        remaining = {i for i in range(n) if not (deleted >> i) & 1}
        odd = []
        while remaining:
            stack = [remaining.pop()]
            component = 0
            while stack:
                vertex = stack.pop()
                component |= 1 << vertex
                fresh = remaining.intersection(neighbors[vertex])
                remaining.difference_update(fresh)
                stack.extend(fresh)
            if component.bit_count() % 2:
                odd.append(component)
        require(len(odd) <= deleted.bit_count(), "Tutte condition")
        mass = sum(contraction(cut(edges, mask), y) for mask in odd)
        require(len(odd) <= mass <= deleted.bit_count(), "odd boundary charge")


def subtract_matching(n, edges, y, matching, weight):
    # Move past y away from a supported matching and reconstruct y.
    require(0 < weight < 1, "perturbation weight")
    z = [(a-weight*x)/(1-weight) for a,x in zip(y, matching, strict=True)]
    require(min(z) >= 0, "perturbation positivity")
    require(all((1-weight)*b+weight*x == a for a,b,x in zip(y,z,matching)),
            "convex reconstruction")
    for i in range(n):
        require(contraction(z, cut(edges, 1 << i)) == 1, "perturbed degree")
    for mask in range(1, 1 << (n-1)):
        if mask.bit_count() % 2:
            row = cut(edges, mask)
            value = contraction(z, row)
            require(value >= 1, "perturbed odd cut")
            if contraction(y, row) == 1:
                require(value == 1, "preserved active cut")


def integer_dimension(vectors):
    # Preserve rational rank by integer elimination on the final coordinate.
    work = list(vectors)
    dimension = 0
    while work and work[0]:
        pivot = next((r for r in work if r[-1]), None)
        if pivot is None:
            work = [r[:-1] for r in work]
            continue
        dimension += 1
        work.remove(pivot)
        work = [[r[-1]*a-pivot[-1]*b for a,b in zip(pivot[:-1],r[:-1])]
                if r[-1] else r[:-1] for r in work]
    return dimension


def six_vertex_lattice(drop=False):
    # Descend from the whole hull by intersecting supporting hyperplanes.
    # Store each face directly as a set of vertices, including the empty face.
    edges = [(j,i) for i in range(6) for j in range(i)]
    matchings = list(covers(6, edges))
    universe = frozenset(range(len(matchings)))
    require(len(universe) == 15, "six vertex matching count")
    hyperplanes = [frozenset(j for j,M in enumerate(matchings) if i not in M)
                   for i in range(len(edges))]
    # Use one shore per complementary pair. Two different noncomplementary
    # triples cross, so a maximal laminar family takes just one when available.
    triples = {}
    for s in range(32):
        if s.bit_count() == 3:
            row = cut(edges, s)
            triples[s] = frozenset(j for j,M in enumerate(matchings)
                                   if sum(row[i] for i in M) == 1)
    hyperplanes.extend(triples.values())
    require(len(set(hyperplanes)) == 25, "six vertex hyperplanes")
    if drop:
        hyperplanes.pop()
    all_faces = {universe}
    pending = [universe]
    while pending:
        parent = pending.pop()
        for plane in hyperplanes:
            child = parent & plane
            if child not in all_faces:
                all_faces.add(child)
                pending.append(child)
    require(frozenset() in all_faces and len(all_faces) == 5734, "six vertex face count")
    histogram = [0]*10
    for members in all_faces:
        if not members:
            continue
        support = sorted(set().union(*(matchings[j] for j in members)))
        coordinates = [edges[i] for i in support]
        anchor = matchings[min(members)]
        dim = integer_dimension([[int(i in matchings[j])-int(i in anchor) for i in support]
                                 for j in members if j != min(members)])
        codim = len(support)-dim
        require(0 <= dim <= 9 and codim <= 7, "six vertex dimensions")
        histogram[dim] += 1
        degrees = [cut(coordinates, 1 << v) for v in range(6)]
        tight = [cut(coordinates, s) for s,plane in triples.items() if members <= plane]
        require(integer_dimension(degrees+tight) == codim, "six vertex active rank")
        # Test every possible maximal laminar choice up to complement.
        for row in tight:
            require(integer_dimension(degrees+[row]) == codim, "six vertex laminar rank")
    require(histogram[0] == 15 and histogram[-2:] == [25,1] and
            sum((-1)**i*n for i,n in enumerate(histogram)) == 1, "Euler relation")
    return histogram


def check_cut_geometry(n, edges, y, tangent_dim, omit=False):
    m = n//2
    degrees = [cut(edges, 1 << i) for i in range(n)]
    require(all(contraction(y, row) == 1 for row in degrees), "degree equations")
    tight = {}
    for mask in range(1, 1 << (n-1)):
        if mask.bit_count() % 2:
            row = cut(edges, mask)
            value = contraction(y, row)
            require(value >= 1, "odd inequality")
            if value == 1 and not omit:
                tight[mask] = row
    rank = len(basis(degrees + list(tight.values())))
    require(rank + tangent_dim == len(y), "face rank")
    require(rank <= 3*m - 2, "laminar bound")
    kinds = [0, 0]
    laminar = []
    for s in sorted(tight, key=lambda a: (a.bit_count(), a)):
        if all(not (s & t and s & ~t and t & ~s) for t in laminar):
            laminar.append(s)
        for t in tight:
            if t < s and s & t and s & ~t and t & ~s:
                parity = (s & t).bit_count() % 2
                kinds[parity] += 1
                u, v = (s & t, s | t) if parity else (s & ~t, t & ~s)
                require(u in tight and v in tight, "uncrossing membership")
                require(all(a+b == c+d for a,b,c,d in zip(tight[s],tight[t],tight[u],tight[v])),
                        "uncrossing support")
    require(len(basis(degrees+[tight[s] for s in laminar])) == rank, "laminar span")
    laminar_bounds(laminar, n-1)
    return kinds


def covariance_trace(cov, y, directions, m):
    d = len(y)
    k = len(directions)
    require(len(cov) == d and all(len(r) == d for r in cov), "covariance shape")
    require(all(0 < p <= 1 for p in y) and sum(y) == m, "covariance marginals")
    require(len(basis(cov)) == k, "covariance rank")
    require(sum(cov[i][i]/y[i] for i in range(d)) == d-m, "weighted trace")
    require(all(cov[i][i] == p*(1-p) for i,p in enumerate(y)), "binary variance")
    require(all(list(c) == list(r) for c,r in zip(zip(*cov),cov)), "covariance symmetry")
    require(all(sum(r) == 0 for r in cov), "covariance centering")
    require(len(basis(directions+cov)) == k, "covariance range")
    # Work in a rational basis of differences. The square roots in the
    # normalized covariance cancel in the compressed Gram formula.
    scaled = [[v/p for v, p in zip(row, y)] for row in directions]
    gram = [[contraction(u, v) for v in directions] for u in scaled]
    gram_inv = inverse(gram)
    images = [[contraction(row, v) for row in cov] for v in scaled]
    compressed = [[contraction(u, v) for v in images] for u in scaled]
    # Rank and trace alone permit negative eigenvalues. Positive successive
    # pivots certify definiteness of this symmetric k by k compression.
    inverse(compressed)
    trace = sum(contraction(u, v) for u, v in zip(gram_inv, compressed))
    require(trace == d-m, "tangent trace")
    for constant in (3, 4):
        if d > constant*m:
            require(k > (1-Q(constant*m,d))*trace, "large support contradiction")


def opposite_laws(quadratic=2, adjustment=Q(1,2)):
    # Two parallel pairs on disjoint endpoints and one matching off the face.
    # The central law is a product on the four atoms, hence entropy optimal.
    edges = [(0,1),(0,1),(2,3),(2,3),(0,2),(1,3)]
    matchings = sorted(tuple(sorted(row)) for row in covers(4, edges))
    require(matchings == [(0,2),(0,3),(1,2),(1,3),(4,5)], "face labels")
    rows = [[int(i in matching) for i in range(6)] for matching in matchings]
    def mean(law):
        require(min(law) >= 0 and sum(law) == 1, "law simplex")
        return [contraction(law, col) for col in zip(*rows)]
    p = [Q(i,6) for i in (1,2,1,2,0)]
    y = mean(p)
    v = [Q(i,2) for i in (1,-1,0,0,0,0)]
    require(sum(a*a/b for a,b in zip(v,y) if b) == 1, "normalized direction")
    score = [sum(a*(x-b)/b for a,b,x in zip(v,y,row) if b) for row in rows]
    require(contraction(p, score) == 0 and contraction(p, [s*s for s in score]) == 1,
            "score moments")
    perturb = [Q(i,128) for i in (1,-1,-1,1,0)]
    change = [Q(i,6) for i in (1,2,-1,-2,0)]
    for t in (Q(1,16), Q(1,8), Q(1,4)):
        laws = []
        for h in (t, -t):
            q = [a+b+h*c for a,b,c in zip(p,perturb,change)]
            require(mean(q) == [a+h*b for a,b in zip(y,v)], "opposite means")
            require(contraction(q, score) == h, "score derivative")
            laws.append(q)
        mid = [(u+w)/2 for u,w in zip(*laws)]
        require(mean(mid) == y and mid != p and mid[-1] == 0, "central fiber")
        # log(p) on positive atoms is constant plus log(2) times the
        # second-pair label. This tests cancellation without rounding logs.
        require(mid[1]+mid[3] == p[1]+p[3], "stationary entropy")
        near = [(1-t)*a for a in p]
        near[-1] = t
        adjusted = [a+adjustment*b for a,b in zip(near, perturb)]
        require(mean(adjusted) == mean(near), "adjusted mean")
        require(entropy_bracket(adjusted)[1] < entropy_bracket(near)[0], "adjusted entropy")
        # With slope one the sum of unnormalized tilts is 2 cosh(t).
        # Bound its positive tail from both sides to distinguish an invalid
        # inequality from an inconclusive interval.
        lower = 2*sum(t**j/factorial(j) for j in range(0,10,2))
        upper = lower+2*t**10/factorial(10)/(1-t*t/132)
        lhs = [sum(interval) for interval in zip(*(entropy_bracket(q) for q in laws))]
        pl, ph = entropy_bracket(p)
        require(lhs[0] <= 2*ph-quadratic*t*t+upper-2, "dual quadratic")
        require(lhs[1] <= 2*pl-quadratic*t*t+lower-2, "dual bracket")


def face(n, edges, constraints=(), omit=False, normalize=True, high_entropy=False):
    m = n//2
    states = [M for M in covers(n, edges)
              if all(sum(cut(edges,s)[i] for i in M)==1 for s in constraints)]
    require(states and all(len(M)==m for M in states), "perfect matching")
    support = sorted(set.union(set(), *states))
    rows = [[int(i in M) for i in support] for M in states]
    d = len(support)
    weights = []
    for M in states:
        # A rational Gibbs law. Log of its density is affine in the indicators.
        weights.append(2**sum(i % 4 == 1 for i in M))
    p = [Q(w, sum(weights)) for w in weights]
    cols = list(zip(*rows))
    y = [contraction(p,col) for col in cols]
    require(sum(y) == m and min(y)>0, "mass")
    active_edges = [edges[i] for i in support]
    tutte_support(n, active_edges, y)
    subtract_matching(n, active_edges, y, rows[0], Q(1, n*sum(weights)))
    tangent = basis([[a-b for a,b in zip(r,rows[0])] for r in rows[1:]])
    kinds = check_cut_geometry(n, [edges[i] for i in support], y, len(tangent), omit)
    cov = [[sum(w for w,a,b in zip(p,col,other) if a and b)-y[i]*y[j]
            for j,other in enumerate(cols)] for i,col in enumerate(cols)]
    covariance_trace(cov, y, tangent, m)
    for mask in constraints:
        check_contraction(n, [edges[i] for i in support], rows, len(tangent), mask, normalize)
    low, high = entropy_bracket(y+[Q(0)]*(len(edges)-d))
    if high_entropy:
        require(low > 2*m and m > 1 and max(y) < Q(1, 4), "high entropy regime")
    law_low, _ = entropy_bracket(p)
    for constant in (3,4,8):
        require(high-law_low <= constant*m*low/(m+low), "entropy comparison")
    # Exact Jensen after clearing denominators and exponentiating.
    denom = sum(weights)
    lhs = Q(1)
    for v in y:
        require((v*denom).denominator == 1, "common denominator")
        lhs *= v**int(v*denom)
    require(lhs >= Q(m,d)**(m*denom), "support Jensen")
    return kinds


def entropy_tests():
    opposite_laws()
    laminar_bounds([], 0)
    laminar_bounds([1,2,4,8,3,12,15], 4)
    complete = lambda n: [(i,j) for i in range(n) for j in range(i+1,n)]
    # For each crossing label both shores have three independent choices.
    two_sided = complete(5)+[(i+5,j+5) for i,j in complete(5)]+[(0,5),(1,6)]
    cases = [(2, [(0,1),(1,0)]*6, ()), (4, [(0,1),(2,3),(0,2)], ()),
             (4, complete(4)+[(1,0),(2,3)], ()), (6, complete(6), (7,)),
             (8, complete(8), (7,)), (8, complete(8), (7,31)),
             (8, [(0,1),(2,3),(4,5),(6,7)], ()), (10, two_sided, (31,))]
    for n in (2,4,6,8):
        cases.append((n, complete(n), ()))
    for mask in range(1,64):
        e = [pair for j,pair in enumerate(complete(4)) if (mask >> j) & 1]
        if any(covers(4,e)):
            cases.append((4,e,()))
    parallel = [edge for edge in complete(4) for _ in range(4)]
    parity = face(4, parallel, high_entropy=True)
    for n,edges,sets in cases:
        counts = face(n,edges,sets)
        parity = [a+b for a,b in zip(parity,counts)]
    require(min(parity)>0, "both parity cases")
    # If k >= d-4m and k <= (1-4m/d)(d-m), subtraction gives m(d-4m)/d <= 0.
    for m in range(1,65):
        for d in range(m, 9*m+2):
            for constant in (3, 4):
                gap = d-constant*m-(1-Q(constant*m,d))*(d-m)
                require(gap == Q(m*(d-constant*m),d), "trace simplification")
                require((gap <= 0) == (d <= constant*m), "trace cutoff")
    lo, hi = ln_base(2)
    require(0 < 2*lo <= 2*hi < 2, "small support")
    triangles = complete(3) + [(i+3,j+3) for i,j in complete(3)]
    count = kill("odd inequality", check_cut_geometry, 6, triangles, [Q(1,2)]*6, 0)
    count += kill("loop", face, 2, [(0,0)])
    count += kill("perfect matching", face, 6, triangles)
    count += kill("face rank", face, 6, complete(6), (7,), True)
    count += kill("conditional mass", face, 10, two_sided, (31,), False, False)
    count += kill("weighted trace", covariance_trace, [[Q(1)]], [Q(1)], [[Q(1)]], 1)
    # Four parallel edges. The corrupted matrix has the correct diagonal,
    # trace, row sums and range, but a negative eigenvalue on (1,1,-1,-1).
    parallel_y = [Q(1,4)]*4
    parallel_basis = [[Q(int(i == j)-int(j == 3)) for j in range(4)] for i in range(3)]
    corrupt = [[Q(6 if i == j else -8 if i^j == 1 else 1,32)
                for j in range(4)] for i in range(4)]
    bad_vector = [1,1,-1,-1]
    require([contraction(row,bad_vector) for row in corrupt] ==
            [Q(-v,8) for v in bad_vector], "negative eigenpair")
    count += kill("positive pivot", covariance_trace, corrupt, parallel_y, parallel_basis, 1)
    corrupt[0][2], corrupt[0][1] = corrupt[0][1], corrupt[0][2]
    count += kill("covariance symmetry", covariance_trace, corrupt, parallel_y, parallel_basis, 1)
    count += kill("dual quadratic", opposite_laws, 4)
    count += kill("law simplex", opposite_laws, 2, Q(64))
    count += kill("crossing family", laminar_bounds, [7,14], 4)
    count += kill("laminar ground set", laminar_bounds, [0,1], 1)
    count += kill("Tutte condition", tutte_support, 6, triangles, [Q(1,2)]*6)
    count += kill("perturbation positivity", subtract_matching, 2, [(0,1)]*2,
                  [Q(1,3),Q(2,3)], [1,0], Q(1,2))
    return len(cases)+1, parity, count


def check_contraction(n, edges, rows, k, mask, normalize):
    cross = [i for i, x in enumerate(cut(edges, mask)) if x]
    require(all(sum(row[i] for i in cross) == 1 for row in rows), "not tight")
    projected = []
    projections = []
    # Start from a law that need not factor conditionally on the crossing.
    weights = [Q(2*(j+1), len(rows)*(len(rows)+1)) for j in range(len(rows))]
    original = [contraction(col, weights) for col in zip(*rows)]
    coordinates = []
    for color in (0, 1):
        columns = cross + [i for i, (a, b) in enumerate(edges)
                           if ((mask >> a) & 1) == ((mask >> b) & 1) == color]
        coordinates.append(columns)
        points = {}
        for r, mass in zip(rows, weights, strict=True):
            key = tuple(r[i] for i in columns)
            points[key] = points.get(key, Q(0)) + mass
        projections.append(points)
        anchor = min(points)
        dimension = len(basis([[a-b for a,b in zip(p,anchor)] for p in points]))
        projected.append(dimension)
    c = len(cross)
    require(c >= 1 and k >= sum(projected)-(c-1), "contraction rank")
    glued = {}
    for (p, a), (r, b) in product(*(side.items() for side in projections)):
        if p[:c] != r[:c]:
            continue
        crossing = cross[p[:c].index(1)]
        mass = original[crossing]
        require(mass > 0, "zero conditional denominator")
        indicator = dict(zip(coordinates[0], p, strict=True))
        indicator.update(zip(coordinates[1], r, strict=True))
        row = tuple(indicator[i] for i in range(len(edges)))
        require(row not in glued, "duplicate gluing")
        glued[row] = a*b/mass if normalize else a*b
    require(set(glued) == set(map(tuple, rows)), "gluing")
    require(sum(glued.values()) == 1, "conditional mass")
    new = [contraction(col, glued.values()) for col in zip(*glued)]
    require(new == original, "conditional marginals")
    if n == 10 and mask == 31:
        require(len(glued) == 18 and len(projections[0]) == len(projections[1]) == 6,
                "two-sided choices")
        require(any(glued[tuple(r)] != w for r,w in zip(rows, weights)), "changed joint law")
    sizes = (mask.bit_count()+1, n-mask.bit_count()+1)
    require(all(t % 2 == 0 and 2 <= t < n for t in sizes), "proper shores")
    require(sum(3*t//2-2 for t in sizes)-1 == 3*n//2-2, "rank induction")


TARGETS = ("ForcedNavierStokesComputation", "MatchingEntropy")
SIGNATURES = {
    "balanced_three_stack_realization": "7f21481a0998468d6c4e1cff8575e7d7614c382d4899a3a1c31030e7f0492e60",
    "entropy_main": "13301a1749e5f2553319b55431be4b6baf021f14b5510c912d0d4db8676d1856",
}
BASELINES = {
    "OAI.Transport": (None, "e2e46f239e645c91bd5f49f1d4345e7bd8e1fb068e91603046861663ef9fa3d5"),
    "OAI.Entropy": (308, "687427f9713bc32408ab3a03c66439f19756ee1bdf477951eded86eb522164ee"),
}


def check_definitions(module, code):
    length, expected = BASELINES[module]
    data = " ".join(code.split()[:length]).encode()
    require(sha256(data).hexdigest() == expected, "comparator definitions")


def required_entropy(code):
    require(signature_matches(code, "entropy_main"), "missing entropy target")
    # A theorem heading does not include the namespace, universe declaration
    # or section variables. Pin the comment-free prefix in the target module.
    prefix = " ".join(code.split()).partition("theorem entropy_main")[0].rstrip()
    require(sha256(prefix.encode()).hexdigest() ==
            "909541e20bf549967ec7337293be5bde18a9e125d8f2de1ba7d28574bac95f45",
            "entropy context")


def required_transport(code):
    require(signature_matches(code, "balanced_three_stack_realization"),
            "missing transport target")
    prefix = code.partition("theorem balanced_three_stack_realization")[0]
    context = re.sub(r"(?m)^\s*import\s+[\w.]+\s*$", "", prefix)
    require(" ".join(context.split()) == "namespace OAI.BalancedTransport",
            "transport context")


def reduction_conclusion(code):
    # Compare the conclusion of the conditional reduction to every upstream
    # clause while preserving the distinction between a reduction and a proof.
    body = " ".join(code.split()).partition("theorem realization_of_effective_unique ")[2]
    _, start, tail = body.partition("∃ U f₀ f₁")
    require(start and tail, "missing transport conclusion")
    require(signature_matches("theorem balanced_three_stack_realization : "+start+tail,
                              "balanced_three_stack_realization"), "transport conclusion")


def lean_inventory():
    directory = ROOT / "OAI"
    files = [*directory.rglob("*.lean"), *ROOT.glob("*.lean")]
    modules = {".".join(f.relative_to(ROOT).with_suffix("").parts): f for f in files}
    require(set(BASELINES) <= modules.keys(), "missing definitions")
    sources = {key: hygiene(path.read_text(encoding="utf-8")) for key,path in modules.items()}
    for key in BASELINES:
        check_definitions(key, sources[key])
    count = kill("comparator definitions", check_definitions, "OAI.Transport",
                 sources["OAI.Transport"].replace("Set.Ioo", "Set.Icc", 1))
    count += kill("comparator definitions", check_definitions, "OAI.Entropy",
                  sources["OAI.Entropy"].replace("∃!", "∃", 1))
    checked = set()
    def visit(module, chain):
        require(module not in chain, "import cycle")
        if module in checked:
            return
        for dep in dependencies(sources[module], sources):
            visit(dep, chain | {module})
        checked.add(module)
    for module in sources:
        visit(module, set())
    all_code = "\n".join(sources.values())
    for name in ("swirl_isMaterialFlow", "signalApprox_realName", "spin_div",
                 "driven_comparison", "detection", "entropy_support_bound", "scalar_deficit",
                 "pulse_properties", "entropy_main_of_variation", "entropy_four",
                 "uniform_signal_name", "effective_force_clauses", "realization_of_effective_unique",
                 "comparison_unique", "energy_comparison", "spatial_estimate", "atom_le",
                 "eval_deriv", "exp_name", "pi_name", "eval_error", "effective_velocity",
                 "effective_inertia", "effective_viscosity", "effective_models", "atom_name",
                 "velocity_models", "inertia_models", "viscosity_models", "box_iff", "prMany"):
        require(re.search(r"\b(?:lemma|theorem)\s+"+name+r"\b", all_code), "missing lemma "+name)
    require("OAI.MatchingEntropy" in sources and "OAI.TransportReduction" in sources,
            "missing conclusion module")
    entropy = sources["OAI.MatchingEntropy"]
    required_entropy(entropy)
    count += kill("missing entropy target", required_entropy,
                  re.sub(r"\bentropy_main\b", "weaker_entropy", entropy))
    for old, new in [("Type*", "Type"), ("namespace OAI.", "namespace Other."),
                     ("theorem entropy_main", "private theorem entropy_main"),
                     ("theorem entropy_main", "variable (extra : False)\ninclude extra\n"
                      "theorem entropy_main")]:
        count += kill("entropy context", required_entropy, entropy.replace(old, new, 1))
    reduction = sources["OAI.TransportReduction"]
    reduction_conclusion(reduction)
    for old,new in [("0 < ν →\n          let f", "1 < ν →\n          let f"),
                    ("nameOracle name", "nameOracle (fun _ => 0)"), ("observer", "Set.univ")]:
        count += kill("changed target signature", reduction_conclusion,
                      reduction.replace(old,new,1))
    transport = sources.get("OAI.ForcedNavierStokesComputation","")
    required_transport(transport)
    count += kill("missing transport target", required_transport,
                  transport.replace("balanced_three_stack_realization","weaker_flow",1))
    count += kill("transport context", required_transport,
                  transport.replace("namespace OAI.", "namespace Other.",1))
    count += kill("transport context", required_transport,
                  transport.replace("theorem balanced", "private theorem balanced",1))
    count += kill("changed target signature", required_transport,
                  transport.replace("UniqueInComparison ν f (U M w)", "True",1))
    for name in SIGNATURES:
        present = signature_matches(all_code, name)
        print("Target", name, "signature present, needs review" if present else "absent")
    print("Static Lean checks:", len(checked), "modules, two definition fingerprints")
    return count


def main():
    check_scope(TARGETS)
    check_refs()
    negative = test_guards(TARGETS) + lean_inventory()
    codes, errors = code_tests()
    negative += errors
    print("Machine encoding:", codes, "bounded executions, four reference values")
    rationals, errors = rational_code_tests()
    negative += errors
    print("Rational encodings:", rationals, "valid raw codes below 4096, eight reference pairs")
    tapes, errors = tape_tests()
    negative += errors + profile_tests() + constant_tests()
    angles = rotation_tests()
    jets = field_identities()
    oracles = jets_and_oracle()
    energy_test()
    parts_tests()
    print("Atom recurrence through order", atom_tests(), "and three cube energy tests")
    print("Constants: 24 exponential searches, 11 pi approximations,", absorption_test(),
          "viscosity absorption cases")
    print("Polynomial evaluator:", polynomial_loss(), "signed perturbations,",
          atom_precision(), "reciprocal and angle cases")
    negative += field_mutations()
    print("Flow:", tapes, "tape cases,", angles, "rotations,", jets, "mixed jets,", oracles, "oracle cases")
    faces, parity, errors = entropy_tests()
    negative += errors
    print("Entropy:", faces, "faces, crossing pairs by parity", *parity)
    print("Six vertices, nonempty faces by dimension:", *six_vertex_lattice())
    negative += kill("six vertex face count", six_vertex_lattice, True)
    print("Rejected mutations:", negative)
    print("PASS finite and static checks only")


if __name__ == "__main__":
    main()
