"""Enumerate intersections induced by isometries using only integer arithmetic."""
from collections import defaultdict
from itertools import combinations, permutations, product
import gzip
import json
import sys


def frame(origin, p, q):
    # Dot product and oriented area (times 1296, area divided by sqrt(3)).
    a, b, c, d = (x-y for x,y in zip(p,origin))
    e, f, g, h = (x-y for x,y in zip(q,origin))
    return (a*e+33*b*f+3*c*g+99*d*h, a*f+b*e+3*c*h+3*d*g,
            a*g+33*b*h-c*e-33*d*f, a*h+b*g-c*f-d*e)


def frames(pts):
    result = defaultdict(list)
    for i,j in permutations(range(len(pts)), 2):
        uv = {frame(pts[i],pts[j],p): k for k,p in enumerate(pts)}
        if len(uv) != len(pts):
            raise ValueError('coincident points')
        vu = {(a,b,-c,-d): k for (a,b,c,d),k in uv.items()}
        result[frame(pts[i],pts[j],pts[j])[:2]].append((i,j,uv,vu))
    return result


def intersections(F, G, cutoff=3):
    # A nondegenerate ordered segment with its image specifies two isometries.
    # Keep the first source pair of each intersection to avoid recounting.
    result = set()
    for key in F.keys() & G.keys():
        for i,j,src,_ in F[key]:
            if i>=j:
                continue
            for _,_,pos,neg in G[key]:
                for dst in (pos,neg):
                    keys = src.keys() & dst.keys()
                    if len(keys)<cutoff:
                        continue
                    pairs = tuple(sorted((src[k],dst[k]) for k in keys))
                    if pairs[0][0]==i and pairs[1][0]==j:
                        result.add(pairs)
    return result


def transfers(c, i, j):
    out = set()
    for t in c['transfers']:
        if (i,j) != (t['pa'],t['pb']):
            continue
        for a,b in product(t['u_list'],t['v_list']):
            out.add(tuple(sorted(zip(a,b))))
            if i==j:
                out.add(tuple(sorted(zip(b,a))))
    return out


def spindle():
    return [[0,0,0,0],[36,0,0,0],[18,0,18,0],[54,0,18,0],
            [30,0,0,2],[15,-3,15,1],[45,-3,15,3]]


def triangles(pts):
    unit = {(i,j) for i,j in combinations(range(len(pts)),2)
            if frame(pts[i],pts[j],pts[j])[:2] == (1296,0)}
    tris = [T for T in combinations(range(len(pts)),3)
            if set(combinations(T,2))<=unit]
    return unit,tris


def run(data, new):
    coords = [p["coords"] for p in data["probes"]]
    groups = [frames(points) for points in coords]
    fourth = frames(spindle())
    for points, group in zip(coords, groups):
        embeddings = sum(len(s) == 7 for s in intersections(group, fourth))
        print("Sites, unit edges, unit triangles, spindle embeddings",
              len(points), *map(len, triangles(points)), embeddings)
    for i, j in sorted({(t["pa"], t["pb"]) for t in new}):
        old = transfers(data, i, j)
        maps = intersections(groups[i], groups[j])
        added = [t for t in new if (i, j) == (t["pa"], t["pb"])]
        for t in added:
            for left, right in product(t["u_list"], t["v_list"]):
                match = set(zip(left, right, strict=True))
                if not any(match <= set(m) for m in maps):
                    raise ValueError("no extending isometry")
                if any(match <= set(m) for m in old):
                    raise ValueError("contained in an old transfer")
        print("Probe indices", i, j, "new tables", len(added))


if __name__ == "__main__":
    from pathlib import Path
    with gzip.open(sys.argv[1]) as source:
        probes = json.load(source)
    patch = json.loads(Path(__file__).with_name("patch.json").read_bytes())
    run(probes, patch["extra_transfers"])
