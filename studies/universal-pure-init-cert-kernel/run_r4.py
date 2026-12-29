"""Offline integer and rational replays. No compiler, solver or source execution."""
import ast
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import re
import runpy
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
audit = runpy.run_path(str(ROOT / "audit_lean_corpus.py"))
compat = runpy.run_path(str(ROOT / "compatibility.py"))
require = audit["require"]
controls = []
results = {}


def reject(name, check, *args):
    try:
        check(*args)
    except ValueError as exc:
        controls.append([name, str(exc)])
        return
    raise ValueError("accepted mutation " + name)


def exact_code():
    for name in ("run_r4", "audit_lean_corpus", "compatibility", "recheck"):
        tree = ast.parse((ROOT / (name + ".py")).read_text(encoding="utf-8"))
        for node in ast.walk(tree):
            require(not isinstance(node, ast.Assert), "removable check")
            if isinstance(node, ast.Constant):
                require(type(node.value) not in (float, complex), "inexact number")
            if isinstance(node, ast.Name):
                require(node.id not in ("eval", "exec"), "dynamic evaluation")
            if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
                require(node.func.id not in ("float", "complex"), "inexact constructor")


def snapshot():
    current = audit["audit"]()
    require(audit["encode"](current).encode() == (ROOT / "corpus.json").read_bytes(), "corpus drift")
    sources = {}
    for name, item in current["modules"].items():
        raw = audit["locate"](name + ".lean").read_bytes()
        require(sha256(raw).hexdigest() == item["sha256"], "input changed during audit")
        sources[name] = raw.decode()
    results["corpus"] = current["total"]
    core = (ROOT / "CoreCertKernel.lean").read_bytes()
    info = audit["analyze"](core)
    results["kernel"] = {k: info[k] for k in ("sha256", "lines", "proofs")}
    demo = core.decode().split("namespace Examples\n")[1].split("end Examples")[0]
    lengths = {s.split()[0]: len(s.strip().splitlines()) for s in demo.split("theorem ")[1:]}
    require(len(lengths) >= 6 and max(lengths.values()) < 10, "domain application size")
    results["examples"] = lengths
    good = b'import Init\n/- /- theorem false -/ sorry -/\n@[simp] theorem t : True := by trivial\n'
    require(audit["analyze"](good)["proofs"] == 1, "nested comment")
    for token in ("sorry", "axiom", "native_decide", "admit", "import Std", "/-"):
        reject("source " + token, audit["analyze"], good + token.encode())
    return sources


def theorem_headers(text):
    # Stop at the top-level assignment, skipping named arguments inside binders.
    code = audit["mask"](text)
    headers = []
    for match in audit["DECL"].finditer(code):
        if match["kind"] not in ("theorem", "lemma"):
            continue
        depth = 0
        for i in range(match.end(), len(code)):
            ch = code[i]
            if ch in "([{⟨⦃":
                depth += 1
            elif ch in ")]}⟩⦄":
                depth -= 1
            elif depth == 0 and code.startswith(":=", i):
                headers.append((match["name"], " ".join(code[match.start():i].split())))
                break
        else:
            raise ValueError("incomplete theorem header")
    return headers


def check_receipts(sources):
    records = json.loads((ROOT / "checks.json").read_bytes())
    for name, text in sources.items():
        fixed = compat["revised"](name, text)
        if fixed != text:
            original = theorem_headers(text)
            changed = theorem_headers(fixed)
            if name == "FastMatMulCert":
                changed = [pair for pair in changed if pair[0] != "allThree"]
            require(original == changed, "revised theorem statement")
            audit["analyze"](fixed.encode())
        record = records["modules"][name]
        require(record["original"]["sha256"] == sha256(text.encode()).hexdigest(), name)
        key = "revised" if fixed != text else "original"
        require(record[key]["sha256"] == sha256(fixed.encode()).hexdigest(), "revision drift")
        require(record[key]["status"] == 0, "missing successful compilation receipt")
    require(records["version"] == "4.37.1", "compiler version")
    require(records["core"]["fresh"]["output"] == ["replaying CoreCertKernel with --fresh"],
            "wrong replay target")
    for line in records["core"]["dependencies"]["output"]:
        require(line.endswith(("does not depend on any axioms",
                              "depends on axioms: [propext, Classical.choice, Quot.sound]")),
                "unexpected foundation")
    for key in ("compile", "fresh", "dependencies"):
        rec = records["core"][key]
        require(rec["source"] == results["kernel"]["sha256"] and rec["status"] == 0, key)
    require(sha256((ROOT / "CoreCertKernel.olean").read_bytes()).hexdigest()
            == records["object"], "object drift")


def vector(text):
    require(re.fullmatch(r"\[\s*-?\d+(?:\s*,\s*-?\d+)*\s*\]", text) is not None, "vector syntax")
    return [int(v) for v in text[1:-1].split(",")]


def scheme(source, name):
    body = source.split("def " + name + " : Algorithm ", 1)[1].split(":= [", 1)[1].split("\n\n", 1)[0]
    rows = []
    for line in body.strip()[:-1].splitlines():
        match = re.fullmatch(r"\s*term (\[[^]]+\]) (\[[^]]+\]) (\[[^]]+\]),?", line)
        require(match is not None, "term syntax")
        rows.append([vector(s) for s in match.groups()])
    return rows


def multiplication(rows, n, m, p, length, support):
    dims = (n*m, m*p, n*p)
    require(len(rows) == length, "term count")
    require(all(tuple(map(len, row)) == dims for row in rows), "shape")
    flat = [z for row in rows for v in row for z in v]
    require(all(z in (-1, 0, 1) for z in flat), "ternary")
    require(sum(map(abs, flat)) == support, "support")
    for a, b, c in product(*(range(d) for d in dims)):
        i, j = divmod(a, m)
        k, l = divmod(b, p)
        expected = int(j == k and c == i*p + l)
        require(sum(u[a]*v[b]*w[c] for u, v, w in rows) == expected, "tensor coefficient")
    return n*n*m*m*p*p


def covering(rows, target, volume, bound):
    require(all(w >= 0 and len(row) == len(target) for w, row in rows), "dual weights or width")
    actual = [sum(w*row[i] for w, row in rows) for i in range(len(target))]
    require(actual == target and not any(actual[1:-1]), "dual cancellation")
    a, b = actual[0], -actual[-1]
    require(a > 0 and (bound-1)*a < b*volume <= bound*a, "integer ceiling")


def embedded(sources):
    mm = sources["FastMatMulCert"]
    for name, args in {"strassen": (2,2,2,7,36), "sparse223": (2,2,3,11,52),
                       "sparse335": (3,3,5,36,259)}.items():
        rows = scheme(mm, name)
        results[name] = dict(coefficients=multiplication(rows, *args), terms=args[3], support=args[4])
        rows[0][0][0] *= -1
        reject(name + " sign", multiplication, rows, *args)
        rows[0][0].pop()
        reject(name + " width", multiplication, rows, *args)
    subspace = sources["SubspaceCoveringBounds"]
    for tag, vol, bound in (("27",2**27,380750), ("48",4**8,2737), ("410",4**10,35031)):
        block = subspace.split("def rows" + tag + " : List Term := [", 1)[1].split("\n\n", 1)[0]
        rows = []
        for line in block.strip()[:-1].splitlines():
            match = re.fullmatch(r"\s*\((-?\d+), (\[[^]]+\])\),?", line)
            require(match is not None, "dual syntax")
            rows.append((int(match[1]), vector(match[2])))
        target = vector(subspace.split("combine rows" + tag + " = ")[1].split(" :=")[0])
        covering(rows, target, vol, bound)
        results["rows"+tag] = dict(rows=len(rows), ceiling=bound)
        reject(tag+" ceiling", covering, rows, target, vol, bound+1)
        reject(tag+" weight", covering, [(-1, rows[0][1])] + rows[1:], target, vol, bound)
        rows[0][1][1] += 1
        reject(tag+" coefficient", covering, rows, target, vol, bound)


def minor(sign):
    # Restricted slices I, E12 and E21, followed by exterior multiplication.
    ix = list(product(range(3), range(2), range(2)))
    for i, p, a in ix:
        f = {}
        for j, q, b in ix:
            u = int((p,a) == (q,b))
            v = int((p,q,a) == (0,1,b))
            w = int((p,q,a) == (1,0,b))
            f[j,q,b] = ((-v,u,0),(-w,0,u),(0,-w,v))[i][j]
        for j, q, b in ix:
            inv = (-f[0,1,b], f[1,1,b], f[2,0,b], -f[0,0,b],
                   f[2,1,b]+sign*f[0,0,b], -f[1,0,b]-f[0,1,b])
            require(inv[2*j+q] == int((i,p,a) == (j,q,b)), "inverse minor")


def intervals(a, b, claimed):
    require(a[0] <= a[1] and b[0] <= b[1] and (b[0] > 0 or b[1] < 0), "interval domain")
    corners = [Q(x,y) for x in a for y in b]
    require((min(corners), max(corners)) == claimed, "quotient hull")
    for i, j in product(range(9), repeat=2):
        x = a[0]+(a[1]-a[0])*Q(i,8)
        y = b[0]+(b[1]-b[0])*Q(j,8)
        require(claimed[0] <= Q(x,y) <= claimed[1], "containment")


def radii(y, z, w, r):
    require(y >= 0 and z >= 0 and w >= 0 and r > 0, "radii signs")
    p = y + (z-1)*r + w*r*r
    require(p < 0, "self map")
    require(p+w*r*r < y, "derivative margin")
    require(z+2*w*r < 1 and y+(z+w*r)*r < r, "contraction")
    return str(z+2*w*r)


def gram(a,b,c,l,d):
    require(min(a,d) >= 0, "negative pivot")
    require(b == a*l and c == a*l*l+d, "factorization")
    for x,y in product(range(-4,5), repeat=2):
        require(a*x*x+2*b*x*y+c*y*y == a*(x+l*y)**2 + d*y*y >= 0, "quadratic form")


def clock(k2):
    for c in range(1,9):
        for e in range(c+1):
            value = Q(3*e*(c-e),2*c)
            require(8*value <= 3*c, "clock cap")
            if (c,e) == (2,1):
                require(value == k2, "clock equality")


def risk(factor):
    for s,c,v,a,b in product(range(3), range(-2,3), range(1,4), range(-2,3), range(1,4)):
        loss = s*b*b - factor*c*a*b + v*a*a
        require(v*loss - (s*v-c*c)*b*b == (v*a-c*b)**2, "Wiener square")


def frames(rows):
    dot = lambda x,y: sum(a*b for a,b in zip(x,y,strict=True))
    require(len(rows) == 4 and all(dot(x,x) == 3 for x in rows), "frame norms")
    require(all(dot(x,y) == -1 for i,x in enumerate(rows) for y in rows[i+1:]), "tetrahedron Gram")
    require((len(rows)-3)*3**2 == 3*(len(rows)-1), "Welch equality")


def golay(x, y):
    require(len(x) == len(y) and all(abs(t) == 1 for t in x+y), "binary")
    for k in range(len(x)):
        ac = sum(v[i]*v[i+k] for v in (x,y) for i in range(len(x)-k))
        require(ac == (2*len(x) if k == 0 else 0), "Golay shift")


def moore(n):
    for i in range(n):
        vertices = {i}
        for _ in range(2):
            vertices |= {(j+k) % n for j in vertices for k in (-1,1)}
        require(len(vertices) == n == 1+2+2*(2-1), "diameter-two equality")


def symmetry(order):
    rotate = lambda x: (x+1) % 4
    require(sorted(map(rotate, order)) == sorted(order), "translation")
    require(sum((-1)**i for i in order) == 0, "character")
    xs = [1,0,-1,0]
    require(sum(xs) == sum(x**3 for x in xs) == 0 and 2*sum(x*x for x in xs) == len(xs),
            "circle moments")


def circuit(backward):
    def gate(v):
        x,t,z,u = v
        return x, t^x, z^(u if backward else 0), u
    def form(a,b):
        return sum(a[i]*b[(i+2)%4] for i in range(4)) % 2
    for a,b in product(list(product(range(2),repeat=4)),repeat=2):
        require(gate(gate(a)) == a and form(gate(a),gate(b)) == form(a,b), "symplectic gate")


def cosine(q, factor):
    for j in range(-12,13):
        x = Q(j,12)
        t = [Q(1),x]
        for _ in range(2,len(q)):
            t.append(2*x*t[-1]-t[-2])
        corr = sum(u*v*t[abs(a-b)] for a,u in enumerate(q) for b,v in enumerate(q))
        a = b = h = Q(0)
        for c in reversed(q):
            a,b = c+x*a-(1-x*x)*b, a+x*b
            h = c+x*h
        require(h == sum(c*x**i for i,c in enumerate(q)), "Horner")
        require(corr == a*a + factor*(1-x*x)*b*b >= 0, "correlation square")


def residues(cap):
    for m in range(1,10):
        for b in range(-18,19):
            for r in range(m):
                best = r+m*((b-r)//m)
                require(best <= b < best+m and best % m == r, "residue floor")
    bounds = [10,11,9]
    attainable = [z for z in range(-5,15) if z <= bounds[z%3]]
    require(max(attainable) == cap, "residue branches")


def replay():
    # Corrupt a mathematical parameter after loading, independently of file digests.
    cases = [
        (clock, (Q(3,4),), (Q(1),)),
        (risk, (2,), (1,)),
        (frames, ([(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)],),
                 ([(1,1,1),(1,-1,-1),(-1,1,-1),(1,-1,1)],)),
        (minor, (1,), (-1,)),
        (golay, ([1,1,1,-1],[1,1,-1,1]), ([1,1,1,-1],[1,1,-1,-1])),
        (moore, (5,), (6,)),
        (symmetry, ([0,1,2,3],), ([0,0,2,3],)),
        (circuit, (True,), (False,)),
        (cosine, ([1,-2,Q(1,3),4],1), ([1,-2,Q(1,3),4],-1)),
        (residues, (10,), (11,)),
        (gram, (2,-1,2,Q(-1,2),Q(3,2)), (2,-1,2,Q(-1,2),Q(1,2))),
        (intervals, ((Q(-1,2),2),(-3,-1),(-2,Q(1,2))),
                    ((Q(-1,2),2),(-3,-1),(-2,Q(1,3)))),
        (radii, (Q(1,8),Q(1,4),Q(1,8),1), (Q(1,8),0,Q(3,4),1)),
    ]
    for test, good, bad in cases:
        results[test.__name__] = test(*good) or "pass"
        reject(test.__name__, test, *bad)
    intervals((-1,3),(2,4),(Q(-1,2),Q(3,2)))
    reject("zero interval", intervals, (1,2),(-1,1),(0,1))
    reject("zero endpoint", intervals, (1,2),(0,1),(0,1))
    reject("negative pivot", gram, 2,-1,-1,Q(-1,2),Q(-3,2))
    reject("strict boundary", radii, Q(1,2),0,Q(1,2),1)
    reject("unit derivative", radii, Q(1,4),0,Q(1,2),1)
    gram(2,2,2,1,0)
    for q in ([],[1],[Q(-2,7),1],[2,1,0,-3,7]):
        cosine(q,1)
    for n in range(8):
        s = range(n)
        x, y = [Q(i-1,3) for i in s], [Q(i+2,5) for i in s]
        gap = sum(a*a for a in x)*sum(b*b for b in y)-sum(x[i]*y[i] for i in s)**2
        require(gap == sum((x[i]*y[j]-x[j]*y[i])**2 for i in s for j in range(i)) >= 0,
                "Lagrange identity")
        require(sum((i+1)**3-i**3 for i in s) == n**3, "telescoping")
    results["finite_sums"] = "empty and lengths one through seven"


def main():
    exact_code()
    sources = snapshot()
    embedded(sources)
    replay()
    check_receipts(sources)
    print(audit["encode"]({"passed": results, "rejected": controls, "mutation_count": len(controls)}), end="")


def verify_package():
    manifest = (ROOT / "SHA256SUMS").read_text(encoding="utf-8")
    seen = set()
    for line in manifest.splitlines():
        digest, name = line.split("  ", 1)
        require(name not in seen and Path(name).name == name, "manifest name")
        require(sha256((ROOT / name).read_bytes()).hexdigest() == digest, "digest " + name)
        seen.add(name)
    expected = {"run_r4.py", "audit_lean_corpus.py", "compatibility.py", "recheck.py",
                "CoreCertKernel.lean", "CoreCertKernel.olean", "corpus.json", "checks.json", "R4.txt"}
    require(expected <= seen and len(seen) == len(expected)+1 and
            all(n.endswith(".md") for n in seen-expected), "manifest coverage")
    saved = (ROOT / "R4.txt").read_bytes()
    for flags in (["-I","-B"], ["-I","-O","-B"], ["-I","-B","-W","error"]):
        proc = subprocess.run([sys.executable, *flags, str(ROOT / "run_r4.py")],
                              stdout=subprocess.PIPE, check=True)
        require(proc.stdout == saved, "output drift")
    print("Manifest and three replays passed", sha256(saved).hexdigest())


if __name__ == "__main__":
    if sys.argv[1:] == ["--check"]:
        verify_package()
    elif len(sys.argv) == 1:
        main()
    else:
        raise SystemExit("Usage: run_r4.py [--check]")
