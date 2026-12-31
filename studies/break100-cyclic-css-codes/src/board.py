"""Extract the CSS parameters from the Foundation's public board."""
import csv
import json
import sys
import hashlib
from pathlib import Path


def extract(name, target):
    dataset = json.loads(Path(name).read_text())
    data = dataset["data"]
    def column(key):
        a = data["attrs"][key]
        values = a["v"] if "v" in a else [a["u"][i] for i in a["i"]]
        return [a["p"] + x + a["s"] for x in values]
    rows = []
    for n, k, d, w, slug, tier, kind in zip(*map(column, "n k d w code tier ct".split()), strict=True):
        if kind != "CSS":
            raise ValueError(kind)
        rows.append((int(n), int(k), int(d), int(w), slug, tier))
    print("CSS rows",len(rows),"SHA256",hashlib.sha256(Path(name).read_bytes()).hexdigest())
    with open(target, "w", newline="") as f:
        c = csv.writer(f, lineterminator="\n")
        c.writerow("n k d w slug tier".split())
        c.writerows(sorted(rows))
    return rows


if __name__ == "__main__":
    extract(*sys.argv[1:])
