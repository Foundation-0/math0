import csv
import hashlib
import re
import subprocess
from pathlib import Path


def get(url):
    return subprocess.check_output(["curl", "-fsSL", "--retry", "2", url])


lines = []
for m in range(4, 11):
    rank, author, role, t, _, idx, date, url, _ = list(
        csv.reader(Path(f"audit/qa{m}.csv").read_text().splitlines())
    )[1]
    page = get(url).decode()
    path = re.search(r'href="(/a/\d+.json)" download', page)[1]
    link = "https://qarena.ai" + path
    data = get(link)
    print(m, author, link, data[:100])
    if "creativecommons.org/licenses/by/4.0/" not in page:
        raise RuntimeError(url)
    Path(f"seeds/{m}.json").write_bytes(data)
    lines.append(
        " ".join([str(m), author, t, url, link, hashlib.sha256(data).hexdigest(), "CC-BY-4.0"])
    )
Path("seeds/pins.txt").write_text("\n".join(lines) + "\n")
