from html.parser import HTMLParser
from pathlib import Path
from urllib.request import Request, urlopen
import json, hashlib, datetime as dt


class Read(HTMLParser):
    def __init__(self):
        super().__init__()
        self.tables = []
        self.active = False
        self.skip = False

    def handle_starttag(self, t, a):
        if t == "table":
            self.tables.append([])
        if t == "tr":
            self.tables[-1].append([])
        if t in ("td", "th"):
            self.active = True
            self.tables[-1][-1].append("")
        if t == "sup":
            self.skip = True

    def handle_data(self, d):
        if self.active and not self.skip:
            self.tables[-1][-1][-1] += d.strip()

    def handle_endtag(self, t):
        if t in ("td", "th"):
            self.active = False
        if t == "sup":
            self.skip = False


s = json.loads(Path("evidence/sources.json").read_text())
data = json.loads(Path("evidence/results.json").read_text())
for name in [
    "Andw.html",
    "binary-1.html",
    "ternary-1.html",
    "quaternary-1.html",
    "5ary-1.html",
]:
    src = s[name]
    url = src["url"]
    now = dt.datetime.now(dt.timezone.utc).isoformat()
    req = Request(url, headers={"Cache-Control": "no-cache"})
    with urlopen(req, timeout=20) as f:
        b = f.read()
        digest = hashlib.sha256(b).hexdigest()
        print(name, now, digest, "unchanged", src["sha256"] == digest)
        if digest != src["sha256"]:
            raise ValueError
    parser = Read()
    parser.feed(b.decode())
    count = 0
    for r in data:
        if r["url"] != url:
            continue
        count += 1
        q, n, d, w = r["q"], r["n"], r["d"], r["w"]
        if w:
            t = next(
                t for t in parser.tables if t and t[0][:2] == ["n\\w", str(1 + d // 2)]
            )
            v = next(row for row in t if row and row[0] == str(n))[t[0].index(str(w))]
            lo, hi = map(int, v.split("-"))
        else:
            t = parser.tables[0]
            if q == 2:
                v = next(row for row in t if row[0] == str(n))[
                    t[0].index("d=" + str(d))
                ]
                lo, hi = map(int, v.split("-"))
            else:
                lo, hi = [
                    int(
                        next(row for row in t if row[0] == str(n) + k)[
                            t[0].index(str(d))
                        ]
                    )
                    for k in ("lb", "ub")
                ]
        if (lo, hi) != (r["lower"], r["upper"]):
            raise ValueError((r, lo, hi))
    print(count, "rows matched, both endpoints")
