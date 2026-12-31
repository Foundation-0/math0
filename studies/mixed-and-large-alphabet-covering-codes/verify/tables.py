"""Optional transcription check against three PDF files with known digests."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys


def need(condition):
    if not condition:
        raise ValueError("table check failed")


def extract(path, entry):
    source = Path(path)
    need(hashlib.sha256(source.read_bytes()).hexdigest() == entry["sha256"])
    return subprocess.check_output(["pdftotext", "-layout", str(source), "-"]).decode()


def main():
    if len(sys.argv) != 4:
        sys.exit("expected mixed_tables.pdf 6-21_tables.pdf v16i1r133.pdf")
    refs = json.loads(Path("evidence/sources.json").read_bytes())["records"]
    mixed, uniform, paper = [extract(x,y) for x,y in zip(sys.argv[1:],refs)]
    baseline = json.loads(Path("evidence/baselines.json").read_bytes())
    rows = []
    for line in mixed.split("Key to Tables")[0].splitlines():
        where = re.match(r"\s*(\d+)\s+(\d+)\s+",line)
        if where:
            t,b = map(int,where.groups())
            # Only the final row starts with an exact entry before its intervals.
            start = 2 if (t,b) == (13,1) else 1
            for r,(lo,hi) in enumerate(re.findall(r"(\d+)[–-](\d+)",line),start):
                rows.append([t,b,r,int(lo),int(hi)])
    need(rows == baseline["intervals"] and len(rows) == 260)
    print("All 260 mixed intervals agree with the PDF.")
    for q,n,r,lo,hi in baseline["uniform"]["intervals"]:
        pattern = rf"K{q}\s*\({n},\s*{r}\)\s+{n-r}\s+\d+\s+\d+\s+{lo}\s+{hi}\b"
        need(re.search(pattern,paper))
        block = re.split(rf"Bounds on K{q}\s*\(n, R\)",uniform)[1].split("Bounds on K")[0]
        part = re.split(r"R\s*=\s*4",block)
        start = 1 if r<4 else 4
        row = re.search(rf"^\s*{n}\s+(.+)$",part[int(r>=4)],re.M)
        matches = re.findall(r"([a-z])\s+(\d+)[–-](\d+)",row[1])
        need(matches[r-start] == ("m",str(lo),str(hi)))
    print("All 11 uniform intervals agree with both PDFs.")


if __name__ == "__main__":
    main()

