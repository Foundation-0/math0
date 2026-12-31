"""Recreate the complete portfolio and retain all distinct completed schedules for replay."""

import gzip
import hashlib
import json
import os
import subprocess
from pathlib import Path

import synthesize as s

os.environ["CUDA_VISIBLE_DEVICES"] = ""
os.chdir(Path(__file__).resolve().parent)
for line in Path("seeds/pins.txt").read_text().splitlines():
    m, author, cost, link, url, sha, license_id = line.split()
    if hashlib.sha256(Path(f"seeds/{m}.json").read_bytes()).hexdigest() != sha:
        raise RuntimeError("seed mismatch")
with subprocess.Popen(
    ["./optimizer"], text=True, stdin=subprocess.PIPE, stdout=subprocess.PIPE
) as s.proc:
    for m in range(4, 11):
        s.field(m)
    s.other()
    s.proc.stdin.close()
    if s.proc.wait():
        raise RuntimeError("optimizer failed")
raw = json.dumps(s.search, sort_keys=True, separators=(",", ":")).encode("ascii")
Path("audit/search.json.gz").write_bytes(gzip.compress(raw, mtime=0))
print(
    "Distinct complete schedules", sum(map(len, s.search.values())), hashlib.sha256(raw).hexdigest()
)
