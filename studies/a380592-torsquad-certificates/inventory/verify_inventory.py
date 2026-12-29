"""Offline verification of Dujella's table and reproduction of its JSON inventory."""
import hashlib
from fractions import Fraction
from html import unescape
import json
from pathlib import Path
import re
import runpy

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "torsquad.html.txt"
EXPECTED = "ad8f21142ea9a534665dd6a07bc0a71323799093bff38877cd3d592ffc0e9731"
ROW = re.compile(
    r"(0|Z/\d+Z(?: × Z/\d+Z)?) (\d+)(?: \((\d+)\))?"
    r" (-?d?\d+)(?: \((-?d?\d+)\))? (\[.*\])"
)

def plain(text):
    return unescape(re.sub(r"<[^>]+>", "", text))

def parse(data):
    html = data.decode("utf-8")
    table, footer = html.split("<pre>")[1].split("</pre>")
    fields = {key: int(value) for key, value in re.findall(
        r"\b(d\d+)\s*=\s*(-?\d+)", plain(footer.split("<h3>")[0]))}
    if sorted(fields) != ["d20", "d235", "d250", "d38"] or any(
            len(str(abs(d))) != int(key[1:]) for key, d in fields.items()):
        raise ValueError("invalid field footnote")
    def field(name):
        return fields[name] if name.startswith("d") else int(name)
    rows = []
    for line in plain(table).splitlines():
        line = " ".join(line.split())
        if not line or line.startswith(("_","T ")):
            continue
        match = ROW.fullmatch(line)
        if not match:
            raise ValueError(f"unparsed table row {line!r}")
        group, lower, parity, d, d2, refs = match.groups()
        rows.append(dict(group=[int(n) for n in re.findall(r"Z/(\d+)Z",group)],
                         lower=int(lower), parity_lower=int(parity) if parity else None,
                         d=field(d), parity_d=field(d2 or d) if parity else None,
                         references=re.findall(r"\b[A-Za-z]+\d*\b", refs)))
    expected = ([[]] + [[n] for n in range(2,17)] + [[18]]
                + [[2,2*i] for i in range(1,7)] + [[3,3],[3,6],[4,4]])
    if [r["group"] for r in rows] != expected:
        raise ValueError("admissible group coverage")
    if sum(r["parity_lower"] is not None for r in rows) != 4:
        raise ValueError("conditional ranks")
    return rows

def check_triple(row):
    """Verify the isomorphism to the Diophantine triple in Fraga, section 2."""
    a = Fraction(338256750896, 519329865153)
    b = -1/a
    c = Fraction(2118453423815502078396715008, 395270688488063020499821199375)
    products = (a*b, a*c, b*c)
    roots = (0, Fraction(44175660045337, 44098756684775),
             Fraction(8926353364485863, 8963306864035225))
    if any(v+1 != w*w for v,w in zip(products, roots)):
        raise ValueError("invalid Diophantine triple")
    s = Fraction(421275422609655575, 9535001089)
    beta = 1298283376802401 - s*s
    u, v, w = [beta - s*s*z for z in products]
    coeffs = [0, -(u+v+w), 0, u*v+v*w+w*u, -u*v*w]
    if coeffs != row["a"] or row["d"] != -1:
        raise ValueError("Pe-4x4 differs from the induced curve")

def verify(records=None):
    data = SOURCE.read_bytes()
    if hashlib.sha256(data).hexdigest() != EXPECTED:
        raise ValueError("wrong torsquad snapshot")
    rows = parse(data)
    if records is None:
        records = json.loads((HERE / "records.json").read_text(encoding="utf-8"))
    if json.dumps(records,sort_keys=True) != json.dumps(rows,sort_keys=True):
        raise ValueError("record inventory differs from table")
    links = json.loads((HERE / "links.json").read_text(encoding="utf-8"))
    resources = runpy.run_path(str(HERE / "check_links.py"))["resources"]
    if [(a["ref"],a["url"]) for a in links] != list(resources()):
        raise ValueError("source link inventory changed")
    curves = json.loads((HERE / "inventory_curves.json").read_text(encoding="utf-8"))
    pe, = [curve for curve in curves if curve["id"] == "Pe-4x4"]
    check_triple(pe)
    return rows

if __name__ == "__main__":
    print(f"{len(verify())} quadratic-field records, 4 conditional extensions")
