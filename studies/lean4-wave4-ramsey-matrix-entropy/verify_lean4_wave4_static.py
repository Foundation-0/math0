"""Offline source checks and finite certificates. No elaboration."""
import ast
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, permutations, product
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
REF = HERE / "refs" / "upstream_math" / "lean" / "ComparatorChallenges"
SPECS = {
    'EuclideanRamseyTransitive': (
        '81b6f2afdaff49bc8d2841d1cb1dc094b9d1e0fd12b82e8ab069212f032e397c', 18, 'ad8a08f2d88ef230475ec5fe649582629133bc5bc0315e7a71f5043bec32c8ff',
        """theorem subset_of_finite_transitive_ramsey {s t D : ℕ}
    (a : Fin s → Space D) (y : Fin t → Space D)
    (hs : 0 < s) (ha : Function.Injective a) (_hy : Function.Injective y)
    (htrans : ∀ i j : Fin t, ∃ σ : Equiv.Perm (Fin t),
      (∀ k l : Fin t, dist (y (σ k)) (y (σ l)) = dist (y k) (y l)) ∧ σ i = j)
    (hsub : Set.range a ⊆ Set.range y) : Ramsey a := by""",
        ('OAI', 'EuclideanRamsey', 'TransitiveConsequence')),
    'EuclideanRamseyQuadratic': (
        '18006dbc96b366ba98cc80c1b06946268555636481a3c3eed88b01b8ed42a364', 30, '003c091336ff466216a3f9e56c2779a5187f4dd2b68eb33c42870486d980383c',
        """theorem spherical_quadraticIndependent_ramsey_all {s d : ℕ}
    (a : Fin s → Space d) (ha : Function.Injective a)
    (hspan : affineSpan ℝ (Set.range a) = ⊤)
    (hsphere : ∃ c : Space d, ∃ r : ℝ, ∀ i, dist (a i) c = r)
    (hrows : LinearIndependent (Coeff a)
      (fun i : Fin s => fun q : Option (Fin d) × Option (Fin d) =>
        augmented a i q.1 * augmented a i q.2)) : Ramsey a := by""",
        ('OAI', '', 'EuclideanRamsey')),
    'EuclideanRamseyCircle': (
        '23fabb8603a8f3b916eca92a3e371f10ac55a1fa4bf0fa7c9bd33dfcc0712bba', 17, '14aa17032dcb653c31d50550ab84ca5904563404d849071199678b693b394ce9',
        """theorem at_most_five_circle_points_ramsey {s : ℕ} (a : Fin s → Space 2)
    (hs : 0 < s) (hs5 : s ≤ 5) (ha : Function.Injective a)
    (hsphere : ∃ c : Space 2, ∃ r : ℝ, ∀ i, dist (a i) c = r) : Ramsey a := by""",
        ('OAI', '', 'EuclideanRamsey', 'CircleConsequence')),
    'MatrixRemoval': (
        '1db0fac5a4ddc57a90e9950cfd4e7e4e1681b4c8ce755e6ba5c169f3656b77e9', 62, '8dda72e318b618c051cb4c4e57d6946afaf7fa4ca494f3d88df6903d24f02fdc',
        """theorem no_polynomial_removal_bound :
    ∀ c C : ℝ, 0 < c → 0 < C →
  ∃ n : ℕ, 1 ≤ n ∧
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      ∃ A : BinaryMatrix n,
        fixedDistance A ≥ ε ∧
        (copyCount fixedH A : ℝ) <
          c * Real.rpow ε C * ((n : ℝ) ^ 132) := by""",
        ('OAI', '', 'Problem348')),
    'MetricEntropyDuality': (
        '56e4e4aaa1c1cb998e03aca8f659471996a0428e35736316dfa4cb31f9457cc8', 44, 'ae3e536bab96b5f49939ac33eb4e20eed46bf6a09f554b0febaf0d0986eb060c',
        """theorem exists_entropy_duality_counterexample_with_covers
    (a b : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∃ n : ℕ, 0 < n ∧ ∃ K : Set (RealSpace (Fin n)),
      IsSymmetricConvexBody K ∧
      Coverable K (cube (Fin n)) ∧
      Coverable (polar (cube (Fin n))) (a⁻¹ • polar K) ∧
      b * Real.log (coveringNumber (polar (cube (Fin n))) (a⁻¹ • polar K) : ℝ) <
        Real.log (coveringNumber K (cube (Fin n)) : ℝ) := by""",
        ('OAI', '', 'MetricEntropyDuality')),
}

ORBIT = "slots blocks compose allActions flipRegular pairPower double_orbit splitTemplate symmetricStep groupPower orbitImage"
KERNEL = "rowLift adjugateLift partitionWeights switchableBlocks lineSwitch lagrangeRows rowsToScales finiteLift tensorToScales_of_smoothing clearLaw smoothing_of_halving qExtendStep qExtend qMean qGrowthDiff qExpand qDescent qSeparate qNormalize qEliminate qNoGap halving tensorToScales"
LANDMARKS = (
    ORBIT,
    ORBIT + " " + KERNEL + " coefficientRows",
    ORBIT + " " + KERNEL + " noncollinear separatePair productTest circle_rows",
    "host Axis.signal coincide count_bound unique_seed Safe.corner",
    "net body_of_code collision_bound partition code_stage encode arrayCoverData Real.log_pow",
)


class Failure(ValueError):
    pass


def require(ok, message):
    if not ok:
        raise Failure(message)


def reject(check, expected):
    try:
        check()
    except Failure as exc:
        require(str(exc) == expected, f"wrong diagnostic {exc}")
        return
    raise Failure("mutation escaped " + expected)


def digest(data):
    return sha256(data).hexdigest()


def scan(raw):
    require("uncompiled_source" in raw, "status")
    require(not re.search(r"[\u2013\u2014\u200b-\u200f\u202a-\u202e\u2066-\u2069]|/ho" + "me/", raw), "characters")
    require(not re.search(r"\b(sorry|sorryAx|admit|axioms?)\b", raw), "placeholder")
    depth = 0
    code = []
    for line in raw.splitlines():
        out = []
        i = 0
        while i < len(line):
            pair = line[i:i+2]
            if pair == "--" and not depth:
                break
            if pair in ("/-", "-/"):
                depth += 1 if pair == "/-" else -1
                require(depth >= 0, "comments")
                out.append(" ")
                i += 2
                continue
            if not depth:
                out.append(line[i])
            i += 1
        code.append("".join(out).rstrip())
    require(depth == 0, "comments")
    code = "\n".join(code)
    require(not re.search(r'\b(unsafe|opaque|constant|constants|postulate|native_decide|run_tac|'
                          r'run_cmd|macro|syntax|elab|implemented_by|ofReduceBool|ofReduceNat|'
                          r'initialize|extern|partial)\b|["\x60«»]|^\s*#', code, re.M), "trust")
    stack = []
    pairs = dict(zip("([{⟨", ")]}⟩"))
    for c in code:
        if c in pairs:
            stack.append(pairs[c])
        elif c in pairs.values():
            require(stack and stack.pop() == c, "delimiter")
    require(not stack, "delimiter")
    return code


def source(stem, raw, landmarks):
    _, length, prefix, header, scope = SPECS[stem]
    code = scan(raw)
    require(digest("".join(raw.splitlines(True)[:length]).encode()) == prefix, "context")
    require(not re.search(r"\bimport\b", "\n".join(code.splitlines()[length:])), "imports")
    name = header.split()[1]
    stack = []
    found = []
    for match in re.finditer(r"^\S.*$", code, re.M):
        line = match.group()
        parts = line.removeprefix("noncomputable ").split()
        if parts[0] in ("section", "namespace", "end"):
            value = parts[1] if len(parts) > 1 else ""
            if parts[0] == "end":
                require(stack and stack.pop() == value, "scope")
            else:
                stack.append(value)
        if parts[0] == "theorem" and parts[1] == name:
            require(tuple(stack) == scope, "target scope")
            tail = code[match.start():]
            require(tail.startswith(header + "\n"), "signature")
            require(re.match(r"\n(?:\s*\n)*  \S", tail[len(header):]), "proof body")
            found.append(match.start())
    require(not stack, "scope")
    require(len(found) == 1, "declaration count")
    for token in landmarks.split():
        require(re.search(r"(?<!\w)" + re.escape(token) + r"(?!\w)", code), "missing " + token)
    require(len(re.findall(r"(?<![\w'])"+name+r"(?![\w'])", code)) == 1, "recursive target")
    if stem.endswith(("Circle","Quadratic")):
        require("theorem halving : Halving := by" in code and
                "theorem tensorToScales : TensorToScales :=" in code and
                "tensorToScales_of_smoothing (smoothing_of_halving halving)" in code and
                "AffineLift.tensorToScales" in code[found[0]:], "lift obligation")


def static():
    orbits = set()
    kernels = set()
    for (stem, (full, _, _, header, _)), marks in zip(SPECS.items(), LANDMARKS, strict=True):
        if (HERE / "refs").exists():
            require(digest((REF / (stem + ".lean")).read_bytes()) == full, "reference " + stem)
        text = (HERE / (stem + "Proof.lean")).read_text(encoding="utf-8")
        source(stem, text, marks)
        print(stem, "exact active header")
        reject(lambda: source(stem, text.replace(header, "/- "+header+" -/"), marks),
               "declaration count")
        reject(lambda: source(stem, text.replace(header, header+"\n  exact "+header.split()[1]), marks),
               "recursive target")
        for item in ("sorry", "admit", "axiom", "sorryAx"):
            reject(lambda: scan(text + "\n" + item), "placeholder")
        reject(lambda: scan(text + "\nnative_decide"), "trust")
        reject(lambda: scan(text + "\n/-"), "comments")
        reject(lambda: scan(text + "\n⟨)"), "delimiter")
        reject(lambda: source(stem, text.replace("namespace OAI", "namespace OA", 1), marks), "context")
        last = header.splitlines()[-1]
        reject(lambda: source(stem, text.replace(last, last.replace(":= by", ":=  by")), marks),
               "signature")
        if stem.startswith("Euclidean"):
            orbits.add(text.split("-- Begin orbit kernel\n")[1].split("-- End orbit kernel")[0])
        if stem.endswith(("Circle","Quadratic")):
            old = header.replace(header.split()[1],header.split()[1]+"_of_lift (hlift : TensorToScales)",1)
            reject(lambda: source(stem, text.replace(header, old), marks), "declaration count")
            reject(lambda: source(stem, text.replace("AffineLift.tensorToScales","hlift"), marks),
                   "lift obligation")
            kernels.add(text.split("-- Begin real kernel\n")[1].split("-- End real kernel")[0])
    require(len(orbits) == 1 and len(kernels) == 1, "shared proof mismatch")
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    require(not any(isinstance(n, ast.Assert) or
                    (isinstance(n, ast.Constant) and isinstance(n.value, float))
                    for n in ast.walk(tree)), "inexact verifier")


def orbit_check():
    for m in range(2,6):
        for b in range(1,m):
            def paint(t):
                return t if t <= b else 0
            for pi in permutations(range(m)):
                for j,y in enumerate(pi):
                    old = y if y < b else 0
                    actual = [sorted(paint(pi[k]) for k in range(m) if k != j),
                              sorted(paint(y if k == b else k) for k in range(1,m))]
                    rep = [sorted(paint(k) for k in range(m) if k != old),
                           sorted(paint(old if k == b else k) for k in range(1,m))]
                    require(sorted(actual) == sorted(rep), "split orbit")
                    sigma = tuple(j if k == 0 else 0 if k == j else k for k in pi)
                    require(sigma.index(0) == pi.index(j), "stabilizer")
    for c in product(range(3),repeat=4):
        require(any(c[i] == c[j] for i,j in combinations(range(4),2)), "two active places")
    for n in range(1,17):
        q = F(1,n+2)
        f = [F(1,k+1) for k in range(n)] + [q]
        w = [(u-v)/(1-q) for u,v in zip(f,f[1:])]
        require(min(w) > 0 and sum(w) == 1, "partition")
        for t in range(1,n+1):
            def switch(cut):
                require(t*(q*sum(w[:cut]) + sum(w[cut:])) == 1, "scale")
            switch(t-1)
            reject(lambda: switch(t), "scale")


def dot(x,y):
    return sum(a*b for a,b in zip(x,y,strict=True))


def rows_check():
    lift_check()
    points = [(F(1-t*t,1+t*t),F(2*t,1+t*t)) for t in range(-2,3)]
    for p in points:
        require(dot(p,p) == 1, "radius")
        rest = [x for x in points if x != p]
        def det(u,v,z):
            return (u[0]-z[0])*(v[1]-z[1]) - (u[1]-z[1])*(v[0]-z[0])
        def test(u,v):
            for x in points:
                require((det(*u,x)*det(*v,x) != 0) == (x == p), "isolator")
        test(rest[:2],rest[2:])
        reject(lambda: test(rest[:2],rest[:2]), "isolator")
    u = (F(1,17),F(-2,17))
    pos = [(0,(i,j)) for i,j in ((1,0),(0,1),(-1,0),(0,-1))] + [(2,u)]
    neg = [(j,(0,0)) for j in (1,1,-1,-1)] + [(2,u)]
    def fibers(n):
        for x in product((-1,1),repeat=2):
            def push(law):
                return sorted(c+dot(x,v) for c,v in law)
            require(push(pos) == push(n), "fibers")
    fibers(neg)
    reject(lambda: fibers(neg[1:]+[(0,(0,0))]), "fibers")
    for x in product(range(-3,4),repeat=2):
        def second(law):
            return sum(dot(v,x)**2 for _,v in law)
        corr = (u[0]*x[1]-u[1]*x[0])**2
        require(second(pos)-second(neg) == 2*dot(x,x), "signed moment")
        require(second(neg)+corr == dot(u,u)*dot(x,x), "trace correction")
    require(0 < dot(u,u) < F(2,100), "small trace")



def lift_check():
    poly = lambda t: 5*t**4 + 3*t**3 + t**2
    def trim(f,n):
        return lambda t: F(2**n*f(t)-f(2*t),2**n-4)
    f = trim(trim(poly,4),3)
    require(all(f(i) == i*i for i in range(-8,9)), "degree reduction")
    # One label at zero, with zero intercept and integer slopes.
    def combine(a,b,r):
        return {i:a.get(i,0)+r*b.get(i,0) for i in a.keys() | b.keys()}
    def convolve(a,b):
        v = {}
        for i,x in a.items():
            for j,y in b.items():
                v[i+j] = v.get(i+j,0)+x*y
        return v
    loss = lambda u: sum(max(-x,0)*i*i for i,x in u.items())
    def validate(u):
        require(sum(u.values()) == 0, "zero fiber")
        require(sum(i*i*x for i,x in u.items()) == 1, "moment")
    delta = {0:F(1)}
    p = {1:F(1,2),-1:F(1,2)}
    nu = {i:F(1 if abs(i)==2 else -1,6) for i in (-2,-1,1,2)}
    validate(nu)
    require(loss(nu) == F(1,3), "initial loss")
    cumulative = {}
    power = delta
    for _ in range(8):
        cumulative = combine(cumulative,power,1)
        power = convolve(power,p)
    mu = convolve(nu,cumulative)
    harmonic = combine({0:F(1,3)},p,F(2,3))
    rhs = convolve(combine(power,delta,-1),harmonic)
    require(not any(combine(mu,rhs,-1).values()), "telescoping law")
    reject(lambda: validate(mu), "moment")
    mu = {k:v/8 for k,v in mu.items()}
    validate(mu)
    require(loss(mu) <= loss(nu)/2, "halving")
    reject(lambda: validate(combine(mu,delta,1)), "zero fiber")

def dual_check():
    # A small sublinear cost and all interval comparisons on a rational grid.
    Q = tuple(F(i,3) for i in range(-6,7))
    cost = lambda x: max(-x,0)
    for x,y in product(Q,repeat=2):
        require(cost(x+y) <= cost(x)+cost(y), "cost addition")
        require(cost(abs(y)*x) == abs(y)*cost(x), "cost scaling")
        def separate(k):
            require(k*x-cost(x-1) <= cost(y+1)-k*y, "extension interval")
        separate(-F(2,3))
        if x == y == 1:
            reject(lambda: separate(1), "extension interval")
    # Translation averages of differences telescope, including signed steps.
    f = lambda t: F((t*t+3*t)%13-6,6)
    for t,h,n in product(range(-3,4),range(-3,4),range(1,17)):
        diff = sum(f(t+(k+1)*h)-f(t+k*h) for k in range(n))
        require(diff == f(t+n*h)-f(t) and abs(diff/n) <= F(2,n), "translation")
    # A signed law with identity moment and mixed terms.
    law = [((1,1),F(2)),((1,-1),F(2)),((1,0),F(-3)),((0,1),F(-3))]
    for v in ((F(1,3),F(-2,3)),(F(1),F(0)),(F(-1,2),F(-1,2))):
        def trace(g):
            for x,_ in law:
                require(-dot(x,x) <= g(x) <= 0, "atom bound")
            require(sum(c*g(x) for x,c in law) == -dot(v,v), "trace")
        trace(lambda x: -dot(v,x)**2)
        reject(lambda: trace(lambda x: dot(v,x)**2), "atom bound")
        reject(lambda: trace(lambda x: F(0)), "trace")
    def dyadic(g):
        for t in Q:
            require(g(t+t) == 4*g(t), "dyadic degree")
    dyadic(lambda t: -t*t)
    reject(lambda: dyadic(lambda t: -t**4), "dyadic degree")
    reject(lambda: dyadic(lambda t: -t*t+t), "dyadic degree")


def matrix_check():
    def anchor(i,j):
        return (((i-32) >> (63-j)) & 1) if i >= 32 and j >= 59 else int(i != j)
    require([sum(anchor(i,j) << (63-j) for j in range(59,64)) for i in range(32,64)] ==
            list(range(32)), "bit orientation")
    require(all(sum(anchor(i,j) for i in range(40)) == 39 for j in range(40)), "head")
    def chain(h,parity):
        m = 2**h
        for i in range(2*h):
            small = 2**min(i,2*h-1-i)
            for p,a,b in product(range(2*small),range(small),range(small)):
                if i < h:
                    match = p//2 <= a and p//2 > b and a <= b
                else:
                    match = a <= p//2 and a >= b and p//2 < b
                require(not match, "vertical")
            for p,q,b in product(range(2*small),range(2*small),range(small)):
                if parity and p%2 != q%2:
                    continue
                if i < h:
                    match = b <= q//2 and p//2 <= b and p > q
                else:
                    match = q//2 <= b and (p <= q if i == h else p < q) and p//2 >= b
                require(match == (i == h and p == q and b == p//2), "horizontal")
        for a,b in ((0,1),(0,2),(2,1)):
            cells = {(t[a],t[b]) for x,y in product(range(m),repeat=2)
                     for t in [(x,y,(x+y)%m)]}
            require(len(cells) == m*m, "seed injectivity")
    for h in range(1,6):
        chain(h,True)
    reject(lambda: chain(1,False), "horizontal")
    for h in range(1,5):
        for path in product((0,1),repeat=4*h-1):
            bits = (1,)+path+(0,)
            require(any(x == 1 and y == 0 for x,y in zip(bits,bits[1:])), "propagation")
    for c,exponent in ((F(1,1000000),F(1,2)),(F(1,17),F(7,3)),(F(1,100),F(11))):
        def small(h):
            d = 516*h+2
            n = d * 2**h
            require(d**(2*exponent.numerator) < (c*n)**exponent.denominator, "strict copies")
        small(1024)
        reject(lambda: small(1), "strict copies")


def metric_check():
    coeffs = list(product(range(6),repeat=2))
    for z in ((1,0,0,1),(1,2,-1,3),(0,-3,0,1),(1,-1,-1,1)):
        projections = [(dot(u,z[::2]),dot(u,z[1::2])) for u in coeffs]
        count = projections.count((0,0))
        require(count*6 <= len(coeffs), "collision")
        bad = set()
        for a,b in set(projections)-{(0,0)}:
            zero = {(i,j) for i in range(432) for j in range(432) if a*i+b*j == 0}
            require(len(zero) <= 432, "fiber")
            bad.update(zero)
        require(3*(count*432**2+(36-count)*len(bad)) <= 36*432**2, "discard")
    s = 4
    radii = [3**j-1 for j in range(s+1)]
    points = range(90)
    weights = {0:F(2,7),1:F(-1,7),29:F(3,7),88:F(-1,7)}
    require(sum(map(abs,weights.values())) <= 1, "polar mass")
    for x in points:
        change = F(0)
        for r,outer in zip(radii,radii[1:]):
            todo = set(weights)
            def hit(z):
                return {y for y in todo if abs(y-z) <= r}
            while True:
                pivot = next((z for z in points if sum(abs(weights[y]) for y in hit(z)) > F(1,s)),None)
                if pivot is None:
                    break
                fiber = hit(pivot)
                todo -= fiber
                z = pivot - pivot%2
                for y in fiber:
                    a,b,c = int(abs(x-y)<=r),int(abs(x-z)<=2*r+1),int(abs(x-y)<=outer)
                    require(a <= b <= c, "sandwich")
                    change += weights[y]*(b-a)
            require(sum(abs(weights[y]) for y in hit(x)) <= F(1,s), "residual")
        require(abs(change) <= 1, "telescoping")
    # Sign centers cover and the corners are separated. Check all endpoints
    # of the linear pieces after subtracting a signed maximum coordinate.
    a = F(21,20)
    radius = F(21,20)
    require(1 < radius <= 2, "primal grid")
    def dual(c):
        for t in (0,F(1,10),1,c):
            require(a*radius*(min(10*t,1)-t+abs(t-c)) <= 1, "dual residual")
    dual(F(1,10))
    reject(lambda: dual(F(0)), "dual residual")
    def gap(d,b,p):
        require(d**b < p, "strict power")
    gap(20,2,2**10)
    reject(lambda: gap(32,2,2**10), "strict power")


def main():
    require(sys.argv[1:] in ([],["--strict"]), "arguments")
    static()
    for test in (orbit_check,rows_check,dual_check,matrix_check,metric_check):
        test()
        print(test.__name__, "PASS with mutations")
    print("uncompiled_source | 5/5 active upstream targets | no elaboration")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (Failure,OSError) as error:
        print("FAILED", error)
        sys.exit(1)
