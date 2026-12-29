"""Bind the exact list produced by the two constructors."""

from pathlib import Path
import gzip, hashlib, csv, json

ROOT = Path(__file__).resolve().parent
R = ROOT / "results"
plans = json.loads(gzip.decompress((R / "plans.json.gz").read_bytes())) + json.loads(
    (R / "stitch.json").read_text()
)
files = [r["file"] for r in plans]
if len(files) != len(set(files)) or set(files) != {
    str(f.relative_to(ROOT)) for f in (ROOT / "schemes").glob("*.gz")
}:
    raise ValueError("unexpected scheme file")
with (R / "inventory.csv").open("w") as f:
    w = csv.writer(f, lineterminator="\n")
    w.writerow(["file", "sha256"])
    for p in sorted(files):
        w.writerow([p, hashlib.sha256((ROOT / p).read_bytes()).hexdigest()])
