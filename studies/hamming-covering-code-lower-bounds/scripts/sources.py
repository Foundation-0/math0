"""Optional online comparison. Only citation metadata and lower bounds are retained."""
import csv
import hashlib
import io
import json
import re
import subprocess
from pathlib import Path


def fetch(url):
    return subprocess.run(["curl", "-fsSL", "--retry", "2", "--max-time", "60", url],
                          stdout=subprocess.PIPE, check=True).stdout


def layout(doc):
    return subprocess.run(["pdftotext", "-layout", "-", "-"], input=doc,
                          stdout=subprocess.PIPE, check=True).stdout.decode("utf8")


def key(row):
    return (row["q"], row["n"], row["R"])


def check(value, label):
    if not value:
        raise ValueError(label)


def csv_data(data, historical=False):
    result = {}
    for row in csv.DictReader(io.StringIO(data.decode("utf8"))):
        if historical and row["bound_type"] != "lower":
            continue
        k = tuple(int(row[x]) for x in ("q", "n", "r"))
        check(k not in result, k)
        result[k] = int(row["bound_value" if historical else "lower_bound"])
    return result


def keri_pdf(text):
    # On the rows used here each cited cell is an interval. Locate it by
    # the nearest column heading, including rows with a singleton at R=1.
    cells = {}
    q = None
    columns = {}
    for line in text.splitlines():
        title = re.search(r"Bounds on K(\d+) \(n, R\)", line)
        if title:
            q = int(title[1])
            columns = {}
        if "Key to the tables" in line:
            break
        if "R=1" in line or "R=4" in line:
            columns = {int(m[1]): m.start()+1 for m in re.finditer(r"R=(\d+)", line)}
        row = re.match(r"\s*(\d+)\s", line)
        if not row or not columns:
            continue
        for interval in re.finditer(r"(\d+)[–-](\d+)", line):
            twice_pos = interval.start()+interval.end()-1
            r = min(columns, key=lambda i: abs(2*columns[i]-twice_pos))
            k = q, int(row[1]), r
            check(k not in cells, ("overlapping columns",k))
            cells[k] = int(interval[1])
    return cells


path = Path(__file__).resolve().parents[1] / "evidence"
sources = json.loads((path / "sources.json").read_text(encoding="utf8"))
rows = json.loads((path / "baselines.json").read_text(encoding="ascii"))
documents = {}
for name, info in sources["documents"].items():
    received = fetch(info["url"])
    check(hashlib.sha256(received).hexdigest() == info["sha256"], name + " bytes changed")
    documents[name] = received
    print("Source digest matches", name, flush=True)

printed = keri_pdf(layout(documents["keri5"])) | keri_pdf(layout(documents["keri6"]))
old = csv_data(documents["transcription"], historical=True)
later = csv_data(documents["post_keri"])
formal = csv_data(documents["formal_table"])
comparison = {key(row): row for row in json.loads(documents["comparison"])["entries"]}
ma = {}
page = layout(documents["marosi"]).split("\f")[3]
for fields in re.findall(r"K(\d+)\s*\((\d+),\s*(\d+)\)\s+\d+\s+(\d+)\s+\(\w\)\s+(\d+)", page):
    q,n,r,prior,new = map(int,fields)
    check(prior == old[q,n,r], fields)
    ma[q,n,r] = new
check(len(ma) == 58 and ma.keys() == {key(row) for row in rows if "marosi" in row}, "Table 2")

gp = {}
for line in layout(documents["gijswijt_polak"]).split("Table 3: New lower bounds")[0].splitlines()[-60:]:
    cols = line.split()
    if len(cols) == 6 and cols[0] == "5" and all(x.isdecimal() for x in cols):
        q,n,r,k,v,_ = map(int,cols)
        check(k == old[q,n,r], line)
        gp[q,n,r] = v

game = {}
for line in layout(documents["haas_et_al"]).splitlines():
    hit = re.match(r"\s*K(\d+) \((\d+), (\d+)\)\s+\d+\s+\d+\s+\d+\s+(\d+)\s+\d+", line)
    if hit:
        q,n,r,v = map(int,hit.groups())
        game[q,n,r] = v

live = sources["leaps"]
text = re.sub("<[^>]*>", " ", fetch(live["url"]).decode("utf8"))
value = re.search(r"Lower bound:\s*\$(\d+)\$", text)
check(value and int(value[1]) == live["lower"], "live lower bound changed")
check(sum("leaps" in row for row in rows) == 1, "live parameter count")
for row in rows:
    t = key(row)
    expect = {"keri":old[t], "post_keri":later[t], "formal_table":formal[t]}
    check(printed[t] == comparison[t]["lb"] == old[t], t)
    for table, data in (("marosi", ma), ("gijswijt_polak", gp), ("haas_et_al", game)):
        if t in data:
            expect[table] = data[t]
    if t in gp:
        check(comparison[t]["lb_updated"] == gp[t], t)
    if key(live) == t:
        expect["leaps"] = live["lower"]
    check(max(expect.values()) == row["baseline"], t)
    check(expect == {k:v for k,v in row.items() if k not in ("q","n","R","baseline")}, t)
print(len(rows), "Kéri PDF entries matched both transcriptions.")
print(len(rows), "baselines matched, including every row in Marosi Table 2.")
print("Leaps in Bounds K_5(9,3) lower bound", live["lower"])
