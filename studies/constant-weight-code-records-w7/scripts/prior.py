"""Check the pinned page facts and the consequences of removing coordinates."""
import argparse
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import json
import re
from urllib.request import urlopen

DATA = Path(__file__).resolve().parents[1]/"data"


def check_live(pin):
    with urlopen(pin["source"], timeout=30) as response:
        body = response.read()
        print("Last modified", response.headers.get("Last-Modified"))
    digest = sha256(body).hexdigest()
    print("Page SHA256", digest)
    if digest != pin["sha256"]:
        print("Page has changed since the recorded observation")
    page = body.decode("utf-8")
    for cell in pin["cells"]:
        n = cell["n"]
        regex = r'href="cwc/d8/a%d\.8\.7\.(\d+)H">(\d+)</a>' % n
        hits = re.findall(regex, page)
        if hits != [(str(cell["lower"]), str(cell["lower"]))]:
            raise RuntimeError(f"Review A({n},8,7) on the current page. Links found {hits}")
    print("All seven linked lower bounds still match")


def best_shortening(rows, k):
    # A bit in a column marks a row that would be discarded.
    columns = [sum(1 << j for j, row in enumerate(rows) if row >> p & 1)
               for p in range(41)]
    best = (-1, ())
    for points in combinations(range(41), k):
        lost = 0
        for p in points:
            lost |= columns[p]
        remaining = len(rows)-lost.bit_count()
        if remaining > best[0]:
            best = remaining, points
    return best


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--live", action="store_true", help="also read the public table")
    args = parser.parse_args()
    pin = json.loads((DATA/"prior.json").read_text())
    if args.live:
        check_live(pin)
    seed = next(c for c in pin["cells"] if c["n"] == 41)
    blob = (DATA/"seeds"/Path(seed["file"]).name).read_bytes()
    if sha256(blob).hexdigest() != seed["sha256"]:
        raise ValueError("seed hash")
    rows = [int(s, 16) for s in blob.splitlines()[1:]]
    if len(rows) != 1851 or any(x >> 41 or x.bit_count() != 7 for x in rows):
        raise ValueError("seed dimensions")
    if any((x ^ y).bit_count() < 8 for x, y in combinations(rows, 2)):
        raise ValueError("seed distance")
    print("n table shortened new gain_over_table gain_over_stronger removed")
    for cell in pin["cells"]:
        n = cell["n"]
        old = cell["lower"]
        short, cuts = best_shortening(rows, 41-n) if n < 41 else (0, ())
        total = len((DATA/f"code{n}.txt").read_bytes().splitlines())
        improvement = total - max(old, short)
        if not (improvement > 0 and total <= cell["upper"]):
            raise ValueError(n)
        print(n, old, short or "-", total, total-old, improvement, cuts or "-")


if __name__ == "__main__":
    main()
