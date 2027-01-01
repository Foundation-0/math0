"""Import public baseline Ramsey matrices. Network access is optional for provenance checks."""

import argparse
import hashlib
import json
import re
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
BASE = "https://www.ramseygraphs.org/"
RECORDS = [
    "3-10-39-1",
    "3-11-46-1",
    "3-12-52-1",
    "4-6-35-1",
    "4-7-48-1",
    "4-8-58-1",
    "5-5-42-1",
    "5-6-58-1",
    "3-3-3-3-50-1",
]


def fetch(record, cache):
    *sizes, n, _ = map(int, record.split("-"))
    url = BASE + ("graph/" if len(sizes) == 2 else "coloring/") + record
    if cache:
        page = (cache / (record + ".html")).read_text(encoding="utf-8")
    else:
        with urllib.request.urlopen(url, timeout=30) as stream:
            page = stream.read().decode()
    rows = re.findall(r"^[0-9-]{20,}$", page, flags=re.MULTILINE)
    if len(rows) != n or any(len(row) != n for row in rows):
        raise ValueError(f"Unexpected dimensions at {url}")
    # Ordinary graph adjacency 1 means the small-clique color. Multicolor indices start at 1.
    translation = str.maketrans("10", "01") if len(sizes) == 2 else str.maketrans("1234", "0123")
    out = [(s[:i] + "-" + s[i + 1 :]).translate(translation) for i, s in enumerate(rows)]
    if any(out[i][j] != out[j][i] for i in range(n) for j in range(i)):
        raise ValueError(f"Asymmetry at {url}")
    data = {"kind": "ramsey", "sizes": sizes, "n": n, "matrix": out}
    payload = (json.dumps(data, indent=2) + "\n").encode("ascii")
    fingerprint = hashlib.sha256(("\n".join(rows) + "\n").encode("ascii")).hexdigest()
    return url, fingerprint, payload


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cache", type=Path, help="Optional directory containing ID.html downloads")
    ap.add_argument("--out", type=Path, help="Optional directory for writing imported seeds")
    args = ap.parse_args()
    if args.out:
        args.out.mkdir(exist_ok=True, parents=True)
    for rec in RECORDS:
        url, fp, data = fetch(rec, args.cache)
        print(fp, url)
        target = "ramsey_" + rec.rsplit("-", 1)[0].replace("-", "_") + ".json"
        if args.out:
            (args.out / target).write_bytes(data)
        elif data != (ROOT / "witnesses" / target).read_bytes():
            raise ValueError(f"Fetched seed differs from archive at {url}")


if __name__ == "__main__":
    main()
