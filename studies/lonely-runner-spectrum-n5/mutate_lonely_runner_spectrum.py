"""Read-only negative tests. Compile altered verifier functions in memory."""
import argparse
import ast
from collections import Counter
from fractions import Fraction
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
SOURCE = ROOT.joinpath("verify_lonely_runner_spectrum.py").read_text(encoding="utf-8")


def load(text=SOURCE):
    env = dict(__name__="in_memory_test", __file__=str(ROOT.joinpath("verifier")))
    exec(compile(text, "<in-memory verifier>", "exec"), env)
    return env


def alter(x):
    if isinstance(x, bool):
        return not x
    if isinstance(x, int):
        return x+1
    if isinstance(x, Fraction):
        return x+Fraction(1,7)
    if isinstance(x, str):
        return x[:-1]+("1" if x[-1:] != "1" else "0")
    if x is None:
        return "unexpected row"
    if isinstance(x, dict):
        return {**x, "extra":1}
    if isinstance(x, set):
        return x-{next(iter(x))}
    if isinstance(x, (tuple, list)):
        return type(x)([alter(x[0]), *x[1:]])
    raise TypeError(type(x))



# One alternate mathematical expression per check. Evaluate on the live
# first fixture with its original local variables, including the target.
MUTATIONS = {
    "line-domain": "2*p > q",
    "line-point": "witness([m*a for a in speeds], d, p, q+1)",
    "interval-cover": "right >= 2*q",
    "circuit": "(a*rows[i][0]+b*rows[j][0],a*rows[i][1]+b*rows[j][1],c!=0)",
    "plane-domain": "d <= x < 2*d",
    "plane-point": "witness([a*x+b*y for a,b in rows],d,p+1,q)",
    "cell-volume": "covered-weight[-1]",
    "line-key": "(tag,w[1:5],len(w))",
    "extra-key": "Q(*w[4:6]) in found",
    "plane-key": "(tag,w[1:11],len(w))",
    "four-speed-match": "1-m in found and 2*m != 1",
    "ledger-end": "next(iter(['extra']),None)",
    "ledger-bytes": "sha256(raw[:-1]).hexdigest()",
    "ledger-census": "result[:3]+(lines,)+result[4:]",
    "ball-center": "(dot(a,x)+Q(1,2)).denominator",
    "ball-slack": "all((min(u,1-u)-Q(1,4))**2 >= square for u in x)",
    "ball-cutoff": "cap*square >= Q(7,11)",
    "pivot": "abs(dot(constraint,vectors[0]))",
    "basis-kernel": "[dot(v,r) for r in (a,vectors[0]) for v in vectors]",
    "basis-index": "gcd(*(2*z for z in minors))",
    "segment-parity": "(d>0,(r-sum(a)+1)%2,(s-sum(b))%2)",
    "segment-radius": "min(radii)-d >= 0",
    "segment-facets": "all(2*d*abs(u*s-w*(r+200)) <= sum(abs(u*t-w*l)*z for (l,t),z in zip(cols,radii)) for u,w in cols)",
    "child-basis": "cross((m,-l,0),(s,t,-g))",
    "graph-rows": "ordinary",
    "grid-kernel": "(i*t[0]+j*t[1]+k*t[2]+1)%4",
    "grid-point": "all((a*x+b*y+c*z)%4==0 for a,b,c in rows)",
    "leaf-point": "all(d<=((a*x+b*y)%d)<=3*d for a,b in forms)",
    "critical": "[(v,u) for u,v in critical]",
    "empty-triangle": "h in (0,1)",
    "triangle-polytope": "{t for t in got if t[2]}",
    "center-residues": "[(a,b) for a,b in product(range(4),repeat=2) if (a+b)%4==0]",
    "minimum-M": "min(size(a,b) for a in range(-1,2) for b in range(-2,3))",
    "M-envelope": "all(u<target[0] for u,v in forms)",
    "critical-map": "[dot(row,v) for row in ((0,0,1,1,-1),(0,1,-1,0,1)) for v in zip(*param)]",
    "critical-chart": "abs(dot(param[0],cross(param[2],param[2])))",
    "even-residues": "[(affine(lambda j:a*(1+j)),affine(lambda j:3*(1+j)+1-a*(1+j))) for a in (1,2,3)]",
    "third-band": "affine(lambda j:3*Q(1-(Q(1,4)+j),2)-1-(Q(1,4)+j))",
    "graph-contact": "affine(lambda k:4*k+1)",
    "odd-envelope": "(tuple(map(max,zip(*vals))),tuple(map(min,zip(*vals))),True)",
    "odd-centers": "((8+3*center)%4,0)",
    "odd-first": "(max(gaps)<=0,gaps==(0,0))",
    "odd-value": "affine(lambda s:15+4*s)",
    "odd-primitive": "[gcd(4+4*s,8) for s in range(2)]",
    "odd-integer": "affine(lambda s:Q(8-2*(4*s+3)-2,4))",
    "discrete-contact": "(max(cyclic),[i for i,v in enumerate(cyclic) if v>=2])",
    "parity-elimination": "any(a!=b and sum(c in (0,a^b) for c in rows)-int(0 in (a,b))!=1 for a,b in combinations(rows,2))",
    "spanning-census": "count+1",
    "separated-pair": "all(a!=c and b!=d for (a,b),(c,d) in combinations(row,2))",
    "pattern-binding": "sha256(cases.digest()).hexdigest()",
    "rounding": "(1-Q(1,4),sum(Q(3,4)**i for i in range(3)),Q(7,12))",
    "root-cap": "int(4*Q(37,8))",
    "peak-bound": "sub(mul(f,m+b),mul(b,m))",
    "peak-monotone": "sub(mul(m+u,m+b),mul(m,m+b))",
    "peak-slope": "sub(mul(f,m+b+v),mul(f,m+v))",
    "peak-gap": "sub(mul(f,m+b),mul(b,m))",
    "even-contact": "sub(mul(four,k),mul(k,four))",
    "graph-solve": "sub(mul([(3,'k')],one),four+one)",
    "dominance": "sub(mul([(1,'')],left),mul(q,b))",
    "slice-bezout": "sub(mul(eg,[(1,'wx'),(1,'yz')]),[(1,'Agwx'),(1,'Agyz'),(1,'swNx')])",
    "slice-kernel": "sub([(1,'ab')],[(-1,'ba')])",
    "midpoint": "sub(mul([(1,'d')],[(1,'R')]),[(1,'vR')])",
    "half-arcs": "(2*Q(1,4),2*(1-Q(1,4)))",
    "odd-grid": "affine(lambda j:4*j-(3+2*j))",
    "half-shift": "[norm(2*i,4) for i in (0,1)]",
    "flag-counts": "{k:v for k,v in counts.items() if k!='graph'}",
    "flag-binding": "sha256(digest.encode()).hexdigest()",
    "dual-counts": "(result['covers'],result['intervals'])",
}


def suite():
    tested = Counter()
    failures = []
    def rejects(kind, tag, env, operation):
        try:
            operation()
        except env["Invalid"] as error:
            if error.args == (tag,):
                tested[kind] += 1
                return
            failures.append((kind, tag, "misattributed", str(error)))
        else:
            failures.append((kind, tag, "survived"))
    env = load()
    original = env["equal"]
    first = {}
    def observe(tag, left, right):
        original(tag, left, right)
        if tag not in first:
            first[tag] = left, right
            frame = sys._getframe(1)
            context = dict(env)
            context.update(frame.f_locals)
            expr = compile(MUTATIONS[tag], "<changed expression>", "eval")
            wrong = eval(expr, context)
            rejects("expression", tag, env, lambda: original(tag, wrong, right))
            if env["HITS"][tag] > 1:
                raise RuntimeError("expression survived " + tag)
    env["equal"] = observe
    result = env["audit"]()
    hits = env["HITS"].copy()
    env["guard"](hits)
    env["equal"] = original
    sites = [node.args[0].value for node in ast.walk(ast.parse(SOURCE))
             if isinstance(node, ast.Call) and isinstance(node.func, ast.Name)
             and node.func.id == "equal"]
    if sorted(sites) != sorted(first) or set(sites) != MUTATIONS.keys() or len(sites) != 68:
        raise RuntimeError("missing or duplicate check site")
    # Inject a corrupted result, then a corrupted comparison operand at
    # each real call boundary. Replay an omitted invocation at the count guard.
    for tag, (left, right) in first.items():
        rejects("result", tag, env, lambda: original(tag, alter(left), right))
        rejects("expected", tag, env, lambda: original(tag, left, alter(right)))
        subset = hits.copy()
        subset[tag] -= 1
        rejects("omission", "execution-counts", env, lambda: env["guard"](subset))
    # Leave counts unchanged while substituting one label.
    swapped = hits.copy()
    swapped["plane-point"] -= 1
    swapped["line-point"] += 1
    rejects("binding", "execution-counts", env, lambda: env["guard"](swapped))

    raw = ROOT.joinpath("witnesses.txt").read_bytes()
    r1, r2, rest = raw.split(b"\n", 2)
    for text, tag in ((r2+b"\n"+rest,"line-key"), (r1+b"\n"+r1+b"\n"+rest,"line-key"),
                      (r1.replace(b"1 5 1 5",b"1 5 2 6")+b"\n"+r2+b"\n"+rest,"line-point"),
                      (raw.replace(b"P 0 1",b"P 0 2",1),"plane-key"),
                      (raw.replace(b"E 1 6",b"E 6 1",1),"extra-key"),
                      (raw.replace(b"1 -3 1 2 0 1 2\n",b"1 -3 1 2 0 0 2\n",1),"plane-point")):
        rejects("ledger", tag, env, lambda: env["verify_box"](text))
    def test(tag, f, *args):
        rejects("geometry", tag, env, lambda: env[f](*args))
    test("interval-cover","interval",(1,2,3,4),1,6,1,6)
    test("line-domain","interval",(1,2,3,4),1,5,0,5)
    test("cell-volume","plane",((1,0),(0,1),(1,1),(1,2),(4,0)),1,6,1,1,6)
    test("plane-domain","plane",((1,0),(0,1)),1,2,2,2,2)
    a,b = next(env["parents"]())
    vectors = env["kernel"](a,b)
    certs = env["boxes"](a,b,vectors)
    d,r,s = certs[0]
    test("segment-parity","segment", vectors[0],a,b,(d,r+1,s))
    test("segment-radius","segment", vectors[0],a,b,(1,r,s))
    test("segment-facets","segment", vectors[0],a,b,(d,r+200,s))
    rows = tuple(zip(*vectors))
    test("grid-kernel","leaf",rows,{(1,0,0):16},(1,0,0))
    test("grid-point","leaf",rows,{(1,0,0):0},(1,0,0))
    counts, digest = result["flags"], result["transcript"]
    test("flag-counts","census_check",dict(counts,graph=135),digest)
    test("flag-binding","census_check",counts,alter(digest))

    def changed(old,new,func,tag,*args):
        if SOURCE.count(old) != 1:
            raise RuntimeError("source edit ambiguous: "+old)
        m = load(SOURCE.replace(old,new))
        rejects("source", tag, m, lambda: m[func](*args))
    changed("(-1,2), (3,-2)", "(-1,2), (2,-2)", "triangles", "triangle-polytope")
    changed("4*s+3)*v", "4*s+2)*v", "families","odd-envelope")
    changed("4*center) % 4","3*center) % 4","families","odd-centers")
    changed("if v==3", "if v==2","families","discrete-contact")
    changed("range(8), 6","range(7), 6","parity","spanning-census")
    changed("cases.update(bytes(rows))","cases.update(bytes(reversed(rows)))","parity","pattern-binding")
    changed("Q(4,3)**i","Q(3,4)**i","polynomials","rounding")
    changed("mul(m+u,m+b)", "mul(m+u,m+v)", "polynomials","peak-monotone")
    changed("mul(eg,[(1,'wx')","mul(eg,[(-1,'wx')","polynomials","slice-bezout")
    changed("Q(7, 12*square)", "Q(6, 12*square)", "first_bound","ball-cutoff",(0,0,1,1,1))
    changed("Q(1, 96)", "Q(1, 95)", "first_bound","ball-slack",(0,0,1,1,1))
    changed("rows = list(zip(*vectors))", "vectors[0] = a\n    rows = list(zip(*vectors))", "kernel","basis-kernel",a,b)
    changed("(s, t, g)","(s, t, -g)", "coordinates","child-basis",rows,(2,1,1))
    changed("det(w, u), det(u, v)","det(u, w), det(u, v)", "cuts","circuit",((0,1),(1,0),(1,1)))
    changed("j*q+p","j*q+p-1", "interval","interval-cover",(1,2,3,4),1,5,1,5)
    changed(">= gap:","> gap:", "plane","cell-volume",((1,0),(0,1),(1,1),(1,2),(4,0)),3,13,4,3,13)
    changed("FLAG_SHA = \"8","FLAG_SHA = \"9","census_check","flag-binding",counts,digest)

    flags = ["-I","-B"]
    if sys.flags.optimize:
        flags.append("-O")
    if "error" in sys.warnoptions:
        flags += ["-W","error"]
    for file in ("verify_lonely_runner_spectrum.py","mutate_lonely_runner_spectrum.py",
                 "run_r4.py","search_lonely_runner_spectrum.py"):
        cases = [["--unknown"],["--ch"],["--check","--check"]]
        if file == "run_r4.py":
            cases += [["--write","--write"],["--write","--check"],["--wri"]]
        for tail in cases:
            run = subprocess.run([sys.executable,*flags,str(ROOT.joinpath(file)),*tail],
                                 capture_output=True,check=False)
            if run.returncode != 2 or b"usage:" not in run.stderr or run.stdout:
                failures.append(("cli",file,tail,run.returncode))
            else:
                tested["cli"] += 1
    if failures:
        raise RuntimeError(repr(failures))
    return dict(tested=dict(tested), total=sum(tested.values()), survivors=0, misattributed=0)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument("--check", action="count", default=0)
    if parser.parse_args().check > 1:
        parser.error("duplicate --check")
    print(json.dumps(suite(), sort_keys=True))
