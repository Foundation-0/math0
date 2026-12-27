"""Expand cyclic check patterns, then obtain witnesses and both exact distances."""
import json
import subprocess
import sys
from pathlib import Path


def expand(spec):
    p = spec["period"]
    if "parent" in spec:
        source = Path(__file__).resolve().parents[1] / "data/patterns.json"
        parent = json.loads(source.read_bytes())[spec["parent"]]
        if "parent" in parent or p != 1:
            raise ValueError("parent or period")
        n, h = expand(parent)
        keep = list(range(n))
        for side in "XZ":
            for q in spec["remove_"+side]:
                keep.remove(q)
                h[side] = [r for r in h[side] if q not in r]
        position = {q: j for j, q in enumerate(keep)}
        return len(keep), {t: [[position[j] for j in row if j in position]
                              for row in h[t]] for t in "XZ"}
    rows = spec["base"]
    blocks = 1 + max(j for m in rows.values() for r in m for j, s in r)
    if any(j < 0 or not 0 <= s < p for m in rows.values() for r in m for j, s in r):
        raise ValueError("block entry")
    matrices = {t: [[p*j+(i+s)%p for j, s in row] for row in rows[t]
                    for i in range(p)] for t in "XZ"}
    return blocks*p, matrices


def certify(spec, exe):
    n, h = expand(spec)
    a, b = h["X"], h["Z"]
    w = max(map(len, a+b))
    lines = [[spec["period"], n, len(a), len(b), w]]
    lines.extend([len(r), *r] for r in a+b)
    raw = "".join(" ".join(map(str, line))+"\n" for line in lines)
    log = subprocess.check_output([exe], text=True, input=raw)
    k = int(log.split()[3])
    x, z = [[int(j) for j in line.split(" logical ")[1].split()]
            for line in log.splitlines() if " logical " in line]
    d = min(len(x), len(z))
    code = dict(n=n, k=k, d=d, w=w, period=spec["period"], checks=h,
                witness=dict(X=x, Z=z), dx=len(x), dz=len(z))
    if "exchange" in spec:
        code["exchange"] = spec["exchange"]
    body = json.dumps(code, separators=(",", ":")).replace("],[", "],\n[")+"\n"
    return f"{n}-{k}-{d}", body, log


if __name__ == "__main__":
    root = Path("data/codes")
    expected = set()
    for tag, spec in sorted(json.loads(Path("data/patterns.json").read_text()).items()):
        actual, output, proof = certify(spec, sys.argv[1])
        path = root / (tag+".json")
        if actual != tag or output != path.read_text():
            raise ValueError(tag)
        expected.add(path)
        print(tag, proof, sep="\n", end="", flush=True)
    if expected != set(root.iterdir()) or not expected:
        raise ValueError("file set")
