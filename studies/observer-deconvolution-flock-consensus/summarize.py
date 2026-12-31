"""Render descriptive tables. Gate arithmetic lives exclusively in the exact verifier."""
import csv
import json
from pathlib import Path
from statistics import mean, stdev
from collections import defaultdict
from itertools import product

ROOT = Path(__file__).resolve().parent
E = ROOT / "evidence"
keys = ["weights","bits","d","layer","method"]
methods = ["observer","blind_pair","raw","rms","blind_diag","shuffle"]
metrics = ["snr","cosine","phase","kl","top1"]
groups = defaultdict(list)
with (E/"stream.csv").open() as f:
    for row in csv.DictReader(f):
        groups[tuple(row[k] for k in keys)].append(row)

data={}
with (E/"layer_means.csv").open("w",newline="") as f:
    w=csv.writer(f,lineterminator="\n")
    w.writerow(keys+["n"]+[k+t for k in metrics for t in ("","_sd")])
    for cell in product(("iid","smol"),("4","8"),("256","512","1024")):
        d=data["/".join(cell)]={}
        for m in methods:
            d[m]=[]
            for layer in range(1,33):
                key=cell+(str(layer),m)
                rows=groups[key]
                summary=[]
                for k in metrics:
                    vals=[float(r[k]) for r in rows if r[k]]
                    summary.extend([mean(vals),stdev(vals)] if vals else ["",""])
                w.writerow([*key,len(rows),*summary])
                d[m].append([round(v,8) for v in summary[::2] if v!=""])
with (E/"graph.csv").open() as f:
    graph=list(csv.DictReader(f))
metadata={}
for r in graph:
    key=r["graph"]+"/"+r["n"]
    metadata.setdefault(key,{})[r["method"]]=[int(r[k]) for k in
        ("settled","flops","median_ns","first_hit")]
with (E/"trace.csv").open() as f:
    for r in csv.DictReader(f):
        metadata[r["graph"]+"/"+r["n"]][r["method"]].append(float(r["error"]))
html=(ROOT/"explore.template.html").read_text()
(ROOT/"explore.html").write_text(html.replace("__STREAM__",json.dumps(data,separators=(",",":")))
                                     .replace("__GRAPH__",json.dumps(metadata,separators=(",",":"))))
for name, stats in data.items():
    o,b,r = [stats[m][-1] for m in methods[:3]]
    print("|",name,"|"," | ".join(f"{a:.3f}" for a in
          [r[0],o[0],b[0],o[1]-r[1],o[2]-r[2],o[3],b[3],o[4]*100,b[4]*100]),"|")
for key,d in metadata.items():
    print("|",key,"|"," | ".join(f"{z[0]} / {z[1]:,} / {z[2]/1000:,.1f}" for z in d.values()),"|")
for b in ("4","8"):
    for m in methods:
        samples=[r for key,rows in groups.items() if key[1]==b and key[3:]==("32",m) for r in rows]
        print("|",b,"|",m,"|"," | ".join(f"{mean(float(r[k]) for r in samples):.5f}" for k in metrics),"|")
