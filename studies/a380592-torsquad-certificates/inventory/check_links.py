"""Recheck individual curve resources and row bibliography links with HTTPS GET."""
from datetime import datetime, timezone
from hashlib import sha256
from html import unescape
from pathlib import Path
import json
import re
import subprocess
import tempfile
import time

HERE = Path(__file__).resolve().parent

def resources():
    html = (HERE / "torsquad.html.txt").read_text(encoding="utf-8")
    used = set(re.findall(r'\b[A-Za-z]+[0-9]*\b', ' '.join(re.findall(r'\[(.*?)\]',html.split("<pre>")[1].split("</pre>")[0]))))
    refs = re.sub(r'<!--.*?-->', '', html.split("<h3>References:</h3>")[1], flags=re.S)
    for block in refs.split("<p>"):
        entry = re.match(r'\s*\[(\w+)\]', block)
        if entry is None:
            continue
        ref = entry[1]
        link = re.search(r'href="(https?://[^"]+)"', block)
        if link and (ref in used or ref in {"DJB","DP3","HHVZ"}):
            yield ref, unescape(link[1]).replace("http://","https://")
    yield "HHVZ (full)", "https://arxiv.org/pdf/2106.06861"
    yield "Ra1 (full)", "https://www.impan.pl/shop/en/publication/transaction/download/product/82420"
    yield "ER (full)", "https://arxiv.org/pdf/math/0403116"
    yield "Fisher (via tors.html)", "https://web.math.pmf.unizg.hr/~duje/tors/z12.html"
    yield "Pe (errata)", "https://web.math.pmf.unizg.hr/~duje/diophell-errata.html"
    yield "Pe (Fraga)", "https://raw.githubusercontent.com/natanaelwf/Solving-Open-Problems/main/dujella-problem-3.9/README.md"

def inspect(ref, url):
    t = time.monotonic_ns()
    entry = {"ref": ref, "url": url, "utc": datetime.now(timezone.utc).isoformat(timespec="seconds")}
    with tempfile.TemporaryDirectory() as folder:
        target = Path(folder) / 'source'
        result = subprocess.run(["curl","--silent","--show-error","--location","--max-redirs","5",
                                 "--max-time","15","--proto","=https","--output",str(target),
                                 "--write-out","%{http_code} %{content_type}",url],
                                capture_output=True, check=False, text=True)
        entry.update(status=result.stdout, curl_exit=result.returncode, elapsed_ns=time.monotonic_ns()-t)
        if target.exists():
            data = target.read_bytes()
            entry.update(length=len(data), sha256=sha256(data).hexdigest())
            title = re.search(rb"<title[^>]*>(.*?)</title>",data,re.S|re.I)
            if data.startswith(b'%PDF-'):
                entry["format"] = "PDF"
            elif title:
                entry["title"] = unescape(" ".join(title[1].decode("utf-8","replace").split()))[:160]
    return entry

if __name__ == "__main__":
    print(json.dumps([inspect(*item) for item in resources()], ensure_ascii=False,indent=2))
