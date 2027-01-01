"""Read Brouwer's distance sections from a saved response on standard input."""

import hashlib
import html
import json
import re
import sys

raw = sys.stdin.buffer.read()
page = re.sub(r"<!--.*?-->", "", raw.decode(), flags=re.DOTALL)
cells = {}


def clean(s):
    return re.sub(
        r"\s+",
        "",
        html.unescape(
            re.sub(
                r"<.*?>",
                "",
                re.sub(r"<sup>.*?</sup>", "", s, flags=re.DOTALL),
                flags=re.DOTALL,
            )
        ),
    )


def keep(n, d, w, entry, only_lower=False):
    if not entry or not 5 <= w <= 12 or n > 80:
        return
    m = re.fullmatch(r"(\d+)\.?(?:-(\d+|\.\.\.))?", entry)
    if not m:
        raise ValueError((n, d, w, entry))
    lo = int(m[1])
    hi = None if only_lower or m[2] == "..." else int(m[2] or lo)
    if hi is not None and hi < lo:
        raise ValueError((n, d, w, entry))
    if (n, d, w) in cells:
        earlier, h = cells[n, d, w]
        lo = max(earlier, lo)
        if hi is None:
            hi = h
        if h != hi:
            raise ValueError((n, d, w, h, hi))
    cells[n, d, w] = lo, hi


def rows(table):
    for row in re.findall(r"<tr[^>]*>(.*?)</tr>", table, re.DOTALL):
        r = [clean(s) for s in re.findall(r"<t[dh][^>]*>(.*?)</t[dh]>", row, re.DOTALL)]
        if any(r):
            yield r


for d in (6, 8, 10, 12):
    section = page.split(f'<a name="d{d}">')[1].split("<h1>")[0]
    r = rows(section.split("</table>")[0])
    weights = list(map(int, next(r)[1:]))
    for line in r:
        if not line[0].isdigit():
            continue
        n = int(line[0])
        if len(line) - 1 != n // 2 - weights[0] + 1:
            raise ValueError(line)
        for w, e in zip(weights, line[1:]):
            keep(n, d, w, e)
    for heading, part in re.findall(
        r"<h3>(.*?)</h3>(.*?)(?=<h3>|$)", section, re.DOTALL
    ):
        m = re.search(r"(Valuesof|Lowerboundsfor)A\(n,\d+,(\d+)\)", clean(heading))
        if not m:
            continue
        w = int(m[2])
        r = rows(part.split("</table>")[0])
        for line in r:
            for n, e in zip(line, next(r), strict=True):
                keep(int(n), d, w, e, m[1] == "Lowerboundsfor")
out = {
    "url": "https://aeb.win.tue.nl/codes/Andw.html",
    "sha256": hashlib.sha256(raw).hexdigest(),
    "columns": ["n", "d", "w", "lower", "upper"],
    "rows": [[*k, *v] for k, v in sorted(cells.items())],
}
print(json.dumps(out, separators=(",", ":")).replace("],[", "],\n["))
