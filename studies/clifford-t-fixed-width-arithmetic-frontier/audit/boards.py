import hashlib
import re
import subprocess
from pathlib import Path


def fetch(link):
    return subprocess.check_output(["curl", "-fsSL", "--retry", "2", link])


base = "https://www.tokensforprogress.org"
index = fetch(base + "/campaigns/clifford-t-records").decode()
for link, name in re.findall(
    r'<a href="(/problems/prb_\w+)"><span class="exp-title">Best TfP-verified T-count for ([^<]+)',
    index,
):
    if not Path("refs", name + ".qc").exists():
        continue
    page = fetch(base + link).decode()
    matches = re.findall(r'href="(/verifications/vrn_\w+)"[^>]*>verified</a> · (\d+) T gates', page)
    record = min([(int(t), base + v) for v, t in matches], default=("-", "-"))
    url = (
        base
        + re.search(r'href="(/api/problem-revisions/[^"]+/reference/reference_circuit)"', page)[1]
    )
    ref = fetch(url)
    # The campaign expands CCZ to H CCX H. Verify every instruction and wire.
    qc = Path("refs", name + ".qc").read_text()
    wires = qc.splitlines()[0].split()[1:]
    goal = []
    for row in qc.split("BEGIN")[1].split("END")[0].splitlines():
        if not row.strip():
            continue
        op, *w = row.split()
        q = [wires.index(x) for x in w]
        if op in ["Z", "Zd"]:
            goal.extend([("h", q[-1]), ("ccx", *q), ("h", q[-1])])
        else:
            goal.append(({"X": "x", "tof": "cx", "H": "h"}[op], *q))
    body = ref.decode().splitlines()
    if int(re.search(r"\[(\d+)\]", body[2])[1]) != len(wires):
        raise ValueError("width")
    actual = [
        (row.split()[0], *map(int, re.findall(r"\[(\d+)\]", row)))
        for row in body[3:]
        if row.strip()
    ]
    if goal != actual:
        raise ValueError(name)
    print(name, *record, base + link, url, hashlib.sha256(ref).hexdigest(), flush=True)
