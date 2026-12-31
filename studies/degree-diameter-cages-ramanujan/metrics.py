"""Routing, cut witnesses, and lower bounds. Arcs counted in both directions."""
from collections import Counter
import csv
from fractions import Fraction as F
from io import StringIO
from math import ceil
import subprocess
from graph_core import need, c_input, ratio, digest
from bisect_proof import solve, quadrangle


def cut_size(doc, side):
    n = doc["n"]
    need(all(type(u) is int and 0 <= u < n for u in side) and side == sorted(set(side)), "cut indices")
    s = set(side)
    return sum((u in s) != (v in s) for u,v in doc["edges"])


def find_cut(doc, exe):
    result = list(map(int,subprocess.check_output([exe],input=c_input(doc)).split()))
    need(result[0]==cut_size(doc,result[1:]), "cut search")
    return result[1:]


def mms_bound(doc,spec):
    # q equal-sized blocks per layer. Check that the complementary
    # eigenspace has maximum eigenvalue <= b-1, where b=(q-1)/2.
    q = doc["construction"]["q"]
    b = (q-1)//2
    f = {tuple(p):m for p,m in spec["factors"]}
    need(doc["n"]==2*q*q and spec["degree"]==q+b, "MMS parameters")
    if q == 5:
        need(f=={(-7,1):1,(-2,1):28,(3,1):21}, "Hoffman-Singleton factors")
        return 65
    need(f=={(-q-b,1):1,(-b,1):2*q-2,(q-b,1):1,((1-5*q)//4,1,1):q*(q-1)},
         "MMS eigenspaces")
    need((2*b-1)**2 >= 5*q, "MMS separation")
    counts = [Counter() for _ in range(doc["n"])]
    for u,v in doc["edges"]:
        counts[u][v//q] += 1
        counts[v][u//q] += 1
    for u,row in enumerate(counts):
        block = u//q
        other = q if block<q else 0
        need(row==Counter({block:b, **{j:1 for j in range(other,other+q)}}), "MMS quotient")
    # The balanced sign vector costs at least 2q extra in the quadratic
    # form over the ordinary spectral lower bound, see report.
    return q*(q*q+1)//2


BB = {"vt_directed_3_4":(52,F(383,100)), "vt_directed_4_3":(68,F(5)),
      "general_3_5":(17,F(2415,1000)), "cage_k4_g8":(36,F(245,100)),
      "cage_k4_g7":(28,F(26874,10000)),
      "morgenstern_4":(16,F(2303,1000))}
MMS = {"slim_5","slim_13","slim_17","mms_13_2"}


def branch(doc,exe,size,threshold,alpha):
    if doc["id"] == "cage_k4_g8":
        return [size,threshold,quadrangle(doc,exe,size,threshold)]
    visits, witness = solve(doc,exe,threshold,alpha,size)
    need(not witness, "bisection bound not proved")
    return [size,threshold,visits]


def audit(doc, stats, spec, side, exe):
    n, k, key = doc["n"], doc["n"]//2, doc["id"]
    d,D,di = stats["degree"],stats["diameter"],doc["directed"]
    need(len(side)==k, "unbalanced")
    cut = cut_size(doc,side)
    # Every crossing ordered route uses a cut edge. At most L shortest
    # endpoint pairs can use one fixed orientation, by prefix/suffix counts.
    b = max(d,stats["max_in"]) if di else d-1
    L = sum((j+1)*b**j for j in range(D))
    gap = F(2 if di else 1,L)*n
    if spec:
        # In a directed example every simple-projection crossing edge
        # contributes at least one crossing arc.
        gap = max(gap,F(*spec["gap"][0]))
    regular = stats["min_degree"]==d and stats["min_in"]==stats["max_in"]==d
    total = 2*d if di else d
    def bound(t):
        lo = ceil(gap*t*(n-t)/n)
        if regular:
            lo += (t*total-lo)%2
        return lo
    lower = bound(k)
    tests = []
    proof = "routing and parity" if not spec else "routing, spectrum and parity"
    if key in MMS:
        lower = max(lower,mms_bound(doc,spec))
        proof = "MMS spectral subspaces and integer coordinates"
    if key in BB:
        target, alpha = BB[key]
        need(regular and cut==target and total*k%2==target%2, "branch parity")
        tests.append(branch(doc,exe,k,target-2,alpha))
        lower = target
        proof = "integer branch and bound"
    need(lower<=cut,"cut below lower bound")
    h_upper,h_side = F(cut,k),side
    if key=="morgenstern_4":
        omit = {0,1,2,3,4,5,6,7,8,9,10,12,14,17,19,21,22,23,26,27,30,31,36,37,40,41,44,45,46,52,59}
        h_side = sorted(set(range(n))-omit)
        h_upper = F(cut_size(doc,h_side),len(h_side))
        need(h_upper == F(15,29), "Cheeger witness")
    if key=="general_3_5":
        omit = {0,1,2,3,4,5,6,7,8,9,10,14,15,16,17,18,19,20,24,27,28,29,31,32,33,34,35,36,39,44,54,55,61,62,66,67}
        h_side = sorted(set(range(n))-omit)
        h_upper = F(cut_size(doc,h_side),len(h_side))
        need(h_upper == F(8,17), "Cheeger witness")
    if key in BB:
        alpha = F(5071,1000) if key=="vt_directed_4_3" else BB[key][1]
        for t in range(1,k):
            target = ceil(t*h_upper)-1
            target -= (target-total*t)%2
            if bound(t) <= target:
                tests.append(branch(doc,exe,t,target,alpha))
        h_lower = h_upper
    else:
        h_lower = min([F(lower,k)]+[F(bound(t),t) for t in range(1,k)])
    need(h_lower<=h_upper,"expansion bounds")
    result = dict(side=side,lower=lower,upper=cut,minimum_proved=cut==lower,
                  argument=proof,exclusions=tests,route_capacity=L,
                  expansion_lower=ratio(h_lower),expansion_upper=ratio(h_upper),
                  expansion_proved=h_lower==h_upper)
    if h_side!=side:
        result["expansion_side"] = h_side
    if di:
        s = set(side)
        out = sum(u in s and v not in s for u,v in doc["edges"])
        need(not regular or 2*out==cut,"Eulerian balance")
        result["directed_out_in"] = [out,cut-out]
    record = dict(id=key, label=doc["label"], witness_sha256=digest(doc),
                  distances=stats, bisection=result)
    if key.startswith("vt_directed_"):
        from routing import routing
        routes = routing(doc)
        need(routes["total_hops"]==sum(i*v for i,v in enumerate(stats["hops"])),
             "word lengths disagree with all-pairs distances")
        record["routing"] = routes
    return record


def csv_text(records):
    def fmt(q):
        return str(F(*q))
    stream = StringIO()
    w = csv.writer(stream,lineterminator="\n")
    w.writerow(["id","class","label","prior_order","n","edges_or_arcs","degree_min","degree",
                "D","g","mean_hops","ordered_hop_histogram_from_1","bisection_lb","cut",
                "exact_bisection","h_lb","h_ub","spectral_graph","Ramanujan",
                "below","above","gap_lb","gap_ub"])
    for folder,doc,metric,spec in sorted(records,key=lambda r:r[1]["id"]):
        t = metric["distances"]
        b = metric["bisection"]
        row = [doc["id"],folder,doc["label"],doc["baseline"].get("order"),doc["n"],len(doc["edges"]),
               t["min_degree"],t["degree"],t["diameter"],t["girth"],fmt(t["mean_hops"]),
               " ".join(map(str,t["hops"][1:])),b["lower"],b["upper"],b["minimum_proved"],
               fmt(b["expansion_lower"]),fmt(b["expansion_upper"])]
        row += (["simple projection" if doc["directed"] else "original",spec["ramanujan"],
                 *spec["strict_outside"],*map(fmt,spec["gap"])] if spec else [""]*6)
        w.writerow(row)
    return stream.getvalue()
