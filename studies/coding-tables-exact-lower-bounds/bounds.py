"""Check the comparison data and optionally fetch the current table."""
import csv
from hashlib import sha256
from pathlib import Path
import re
import sys
from urllib.request import urlopen

URL = "https://aeb.win.tue.nl/codes/Andw.html"
DIGEST = "46334a0c8d9c17beb9a6aa587c0fefa4d794090b2bb1becccc5122ca12eeee71"
with (Path(__file__).parent.joinpath("data", "bounds.tsv")).open(encoding="ascii") as handle:
    table = {int(row["n"]): (int(row["lower"]), int(row["upper"]), row["credit"])
             for row in csv.DictReader(handle, delimiter="\t")}
if list(table) != list(range(56, 65)):
    raise ValueError("incomplete comparison")

if sys.argv[1:] == ["--live"]:
    with urlopen(URL, timeout=30) as response:
        page = response.read()
    digest = sha256(page).hexdigest()
    print("Page SHA256", digest, "unchanged" if digest == DIGEST else "changed")
    section = page.decode("utf-8").split("Values of A(n,10,8)</h3>", 1)[1].split("</table>", 1)[0]
    cells = re.findall(r'cwc/d10/a(\d+)\.10\.8\.(\d+)H">(\d+)</a><sup>(\w+)</sup>-(\d+)', section)
    live = {int(n): (int(value), int(upper), author)
            for n, size, value, author, upper in cells if size == value and 56 <= int(n) <= 64}
    if live != table:
        raise SystemExit(f"recheck published entries {live}")
    print("Nine published entries match")
elif sys.argv[1:]:
    raise SystemExit("use --live for the online comparison")

for n, size in [(57, 2916), (60, 3149)]:
    lo, hi, _ = table[n]
    if not lo < size < hi:
        raise ValueError("comparison failed")
    cuts = []
    for start in range(n+1, 65):
        m = table[start][0]
        for length in range(start, n, -1):
            m -= (8*m)//length
        cuts.append(m)
    print(n, "published", lo, hi, "witness", size, "gain", size-lo)
    print("Zero padding from one shorter", table[n-1][0], "averaged shortenings", *cuts)
    if max(cuts + [table[n-1][0]]) > lo:
        raise ValueError("stronger derived lower bound")
