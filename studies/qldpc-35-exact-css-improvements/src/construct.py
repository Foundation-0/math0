"""Replay CSS puncturing and cyclic expansions. Run from the study's root."""
import json
import subprocess
import sys
from pathlib import Path


def build(slug, drop_x, drop_z, distance):
    total, k = map(int, slug.split("-")[:2])
    h = json.loads(Path(f"data/parents/{slug}.json").read_text())
    removed = set(drop_x + drop_z)
    if len(removed) != len(drop_x + drop_z) or not removed <= set(range(total)):
        raise ValueError("invalid punctures")
    keep = sorted(set(range(total)) - removed)
    position = {v: j for j, v in enumerate(keep)}
    checks = {
        side: [[position[q] for q in row if q in position]
               for row in h[side] if set(mask).isdisjoint(row)]
        for side, mask in zip("XZ", (drop_x, drop_z))
    }
    w = max(len(row) for side in checks.values() for row in side)
    return dict(n=len(keep), k=k, d=distance, w=w, parent=slug,
                drop_X=drop_x, drop_Z=drop_z, checks=checks)


def coupled(n, k, d, w, shifts):
    p = n // 6
    if 6*p != n or len(shifts) != 12 or any(not 0 <= x < p for r in shifts for x in r):
        raise ValueError("period or shift")
    def matrix(phase, flip):
        return [[p*((j+flip)%6)+(r+phase*x)%p for j,entry in enumerate(shifts[i:i+6])
                 for x in entry] for i in (0,6) for r in range(p)]
    return dict(n=n, k=k, d=d, w=w, period=p, shifts=shifts,
                checks=dict(X=matrix(1,0),Z=matrix(-1,3)))


def stream(record):
    x, z = map(record["checks"].get, "XZ")
    yield [record["n"], len(x), len(z), record["w"]]
    for row in x + z:
        yield [len(row), *row]


def certify(spec, exe):
    r = build(*spec) if isinstance(spec[0], str) else coupled(*spec)
    tag = "-".join(str(r[key]) for key in ["n", "k", "d"])
    src = "".join(" ".join(map(str, line)) + "\n" for line in stream(r))
    log = subprocess.check_output([exe], text=True, input=src)
    if not log.startswith(f"n {r['n']} k {r['k']} w {r['w']} "):
        raise ValueError(log)
    words = [[int(i) for i in line.split(" logical ")[1].split()]
             for line in log.splitlines() if " logical " in line]
    if len(words) != 2 or any(len(v) != r["d"] for v in words):
        raise ValueError(log)
    r["witness"] = dict(zip("XZ", words))
    print(tag, log, sep="\n", end="")
    out = json.dumps(r, separators=(",", ":")).replace("],[", "],\n[") + "\n"
    return Path("data/codes", tag + ".json"), out


if __name__ == "__main__":
    for spec in json.loads(Path("data/cuts.json").read_text()) + json.loads(Path("data/qc.json").read_text()):
        file, content = certify(spec, sys.argv[1])
        if sys.argv[2:] == ["--write"]:
            file.write_text(content)
        elif file.read_text() != content:
            raise ValueError(file)
