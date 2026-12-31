"""Parse the five HTML snapshots in the directory supplied as argument."""

import sys

from pathlib import Path
import re, html, json


def rows(t):
    t = re.sub("<!--.*?-->|<sup>.*?</sup>", "", t, flags=re.S)
    t = re.sub("2<SUP>([0-9]+)</SUP>", lambda m: str(2 ** int(m[1])), t)
    for line in re.findall(r"<tr>(.*?)</tr>", t, flags=re.I | re.S):
        r = [
            html.unescape(re.sub(r"<.*?>", "", f)).strip()
            for f in re.findall(r"<t[dh].*?>(.*?)</t[dh]>", line, flags=re.S | re.I)
        ]
        if len(r) > 1:
            yield r


def tables():
    cw = {}

    def add(n, d, w, s):
        m = re.fullmatch(r"(\d*)-(\d+)", s)
        if m:
            a, b = int(m[1] or 0), int(m[2])
        elif s.rstrip(".").isdigit():
            a = int(s.rstrip("."))
            b = a if s.endswith(".") else None
        else:
            return
        if (n, d, w) in cw:
            a = max(a, cw[n, d, w][0])
        cw[n, d, w] = (a, b)

    t = (root / "Andw.html").read_text()
    for sec in t.split('<h1><a name="d')[1:]:
        d = int(sec.split('"')[0])
        for i, part in enumerate(sec.split("<table")[1:]):
            rr = list(rows(part.split("</table>")[0]))
            if not i:
                for r in rr[1:]:
                    if r[0].isdigit():
                        for w, s in zip(rr[0][1:], r[1:]):
                            add(int(r[0]), d, int(w), s)
            else:
                if rr[0][0] == "n":
                    continue
                w = {
                    4: [4, 5],
                    6: [4, 5, 6],
                    8: [5, 6, 7, 8],
                    10: [6, 7, 8],
                    12: [7, 8, 12],
                    14: [8, 14],
                    16: [9],
                    18: [10],
                }[d][i - 1]
                for r, s in zip(rr[::2], rr[1::2]):
                    for n, v in zip(r, s):
                        if n.isdigit():
                            add(int(n), d, w, v)
    qary = {}
    for q, file in enumerate(("binary", "ternary", "quaternary", "5ary"), 2):
        rr = list(rows((root / (file + "-1.html")).read_text()))
        for r in rr[1:]:
            n = int(r[0].rstrip("ulb"))
            for ds, v in zip(rr[0][2:], r[2:]):
                d = int(ds.removeprefix("d="))
                if q == 2:
                    a, *b = map(int, v.split("-"))
                    qary[q, n, d] = (a, b[0] if b else a)
                elif r[0].endswith("lb"):
                    b = qary[q, n, d][1]
                    qary[q, n, d] = (b if v == "=" else int(v), b)
                else:
                    qary[q, n, d] = (int(v), int(v))
    return cw, qary


excl = (
    {(n, 8, 7) for n in [*range(37, 48), 26, 52, 53, 55]}
    | {(n, 10, 8) for n in [34, 37, 56, 57, 60]}
    | {(n, 10, 7) for n in [31, 33, 55]}
    | {(n, 10, 12) for n in [30, 31, 32]}
    | {(n, 10, 11) for n in [29, 30]}
    | {(27, 8, 8), (39, 6, 5), (40, 6, 6)}
)
excl |= {(n, 10, w) for w in (11, 12) for n in range(29, 33)}
if __name__ == "__main__":
    import hashlib

    root = Path(sys.argv[1])

    sources = json.loads(Path("evidence/sources.json").read_text())
    urls = [
        "binary-1.html",
        "ternary-1.html",
        "quaternary-1.html",
        "5ary-1.html",
        "Andw.html",
    ]
    for name in urls:
        if (
            hashlib.sha256((root / name).read_bytes()).hexdigest()
            != sources[name]["sha256"]
        ):
            raise ValueError("Source has changed: " + name)
    cw, qa = tables()
    entries = {(q, n, d, 0): v for (q, n, d), v in qa.items()}
    entries.update(
        {(2, n, d, w): v for (n, d, w), v in cw.items() if (n, d, w) not in excl}
    )
    intervals = []
    for (q, n, d, w), (lo, hi) in sorted(entries.items()):
        if hi is None or hi <= lo:
            continue
        source = urls[4 if w else q - 2]
        rec = sources[source]
        intervals.append(
            dict(
                q=q,
                n=n,
                d=d,
                w=w,
                lower=lo or None,
                upper=hi,
                url=rec["url"],
                utc=rec["utc"],
            )
        )
    print(json.dumps(intervals, indent=2))
