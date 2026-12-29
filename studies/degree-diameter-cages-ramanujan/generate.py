"""Offline generation. python-flint 0.9.0 proposes factors, never required for checking."""
import os
from pathlib import Path
import sys

os.environ["CUDA_VISIBLE_DEVICES"] = ""
ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
from graph_core import RES, adjacency, need, load, write, measures, compile_c
from spectra import moments, certify, power_sums
import expanders


def annihilator(t):
    """The Hankel matrix is a Gram matrix of monomials on the spectrum."""
    from flint import fmpz, nmod_mat
    size = (len(t)+1)//2
    rows = [t[i:i+size] for i in range(size)]
    # Modular rank proposes a size only. The exact test tr(p(A)^2)=0 is decisive.
    r = nmod_mat(rows, 1000000007).rank()
    if r == size:
        return None
    modulus, prime = 1,1000000005
    vec = [0]*r
    for _ in range(64):
        prime += 2
        while not fmpz(prime).is_prime():
            prime += 2
        H = nmod_mat([row[:r] for row in rows[:r]],prime)
        rhs = nmod_mat([[-t[i+r]] for i in range(r)],prime)
        try:
            z = H.solve(rhs)
        except ZeroDivisionError:
            continue
        inv = pow(modulus,-1,prime)
        vec = [x + modulus*((int(z[i,0])-x)*inv%prime) for i,x in enumerate(vec)]
        modulus *= prime
        p = [x if 2*x<modulus else x-modulus for x in vec]+[1]
        if sum(x*y*t[i+j] for i,x in enumerate(p) for j,y in enumerate(p))==0:
            return p


def propose(adj, blocks, reps):
    from flint import fmpz_poly, fmpz_mat
    from collections import Counter
    if blocks:
        counter = Counter()
        for block in blocks:
            for p,m in fmpz_poly(block).factor()[1]:
                counter[tuple(map(int,p.coeffs()))] += m
        return sorted([[list(p),m] for p,m in counter.items()])
    n = len(adj)
    if n <= 320 and not reps:
        from flint import fmpz_mat
        matrix = fmpz_mat(n,n)
        for i,row in enumerate(adj):
            for j in row:
                matrix[i,j] = 1
        return sorted([[list(map(int,p.coeffs())),m] for p,m in matrix.charpoly().factor()[1]])
    for length in (16,48,128,256,512):
        tr = moments(adj,length,reps or [(i,1) for i in range(n)])
        p = annihilator(tr)
        if p:
            break
    need(p, "increase moment budget")
    fac = sorted([list(map(int,f.coeffs())) for f,m in fmpz_poly(p).factor()[1]])
    r = len(p)-1
    design = fmpz_mat([power_sums(f,r-1) for f in fac])
    rhs = fmpz_mat([tr[:r]]).transpose()
    sol = (design*design.transpose()).solve(design*rhs)
    return [[f,int(sol[i,0])] for i,f in enumerate(fac)]


def make_spectrum(doc, adj, bip, inputs=None):
    blocks,reps = inputs or expanders.proof_inputs(doc)
    factors = propose(adj,blocks,reps)
    spec = certify(doc,adj,bip,factors,blocks,reps)
    write(RES/"ramanujan_sturm"/(doc["id"]+".json"),spec)
    print(doc["id"], "factors",len(factors), "tails",spec["strict_outside"],
          "endpoints",spec["at_boundary"], "lambda2",spec["lambda2"], flush=True)
    return spec


def regenerate(fresh):
    import tempfile
    from obstruction import arithmetic
    write(RES/"moore_obstruction.json",arithmetic())
    from inventory import graphs, selected
    from metrics import find_cut, audit, csv_text
    records = []
    if fresh:
        expanders.generate()
    with tempfile.TemporaryDirectory(dir=ROOT) as tmp:
        bfs,cut,bb = [Path(tmp)/name for name in ("bfs","cut_search","bisect_proof")]
        for prog in (bfs,cut,bb):
            compile_c(prog.name+".c",prog)
        for folder,doc in graphs():
            a = adjacency(doc)
            stats = measures(doc,a,bfs)
            spec = None
            if selected(doc,a):
                if fresh:
                    sd,sa,blocks,reps = expanders.spectral_graph(doc)
                    bip = stats["bipartite"] if not doc["directed"] else measures(sd,sa,bfs)["bipartite"]
                    spec = make_spectrum(sd,sa,bip,(blocks,reps))
                else:
                    spec = load(RES/"ramanujan_sturm"/(doc["id"]+".json"))
            metric = audit(doc,stats,spec,find_cut(doc,cut),bb)
            write(RES/"metrics"/(doc["id"]+".json"),metric)
            records.append((folder,doc,metric,spec))
            print(doc["id"], "cut",metric["bisection"]["upper"],flush=True)
    (RES/"summary.csv").write_text(csv_text(records),encoding="utf8")


if __name__ == "__main__":
    regenerate("--metrics-only" not in sys.argv)
