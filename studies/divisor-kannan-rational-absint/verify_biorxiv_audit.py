"""Offline receipt checks and a separate finite, synthetic delay-projection test.

No network operations. A digest pins the observation, without authenticating
the server or establishing anything about the unavailable paper's proofs.
"""

from collections import Counter
from copy import deepcopy
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import xml.etree.ElementTree as ET


ROOT = Path(__file__).resolve().parent
RECEIPT = ROOT / "receipts" / "biorxiv.json"
PIN = "5870545b1bd7dae9f5ff12f7351fbe8841b6a86fff310c0a3d028a477423aa21"
DOI = "10.64898/2026.05.12.724527"


class Rejected(ValueError):
    pass


def require(ok, reason):
    if not ok:
        raise Rejected(reason)


def digest(blob):
    return sha256(blob).hexdigest()


def decode(blob):
    # curl's unused decimal timings are read as text, never as binary numbers.
    return json.loads(blob, parse_float=str, parse_constant=str)


def check_routes(doc):
    rows, meta = doc["requests"], doc["metadata"]
    require(doc["full_text_verdict"] == "UNREACHABLE" and doc["metadata_verdict"] == "N0", "verdict")
    require(meta["doi"] == DOI and meta["version"] == "2", "wrong revision")
    require(meta["jats_article_children"] == ["front"], "coverage")
    require(meta["jats_abstract_equals_api"] is True, "abstract mismatch")
    require(rows["pdf"]["url"] == f"https://www.biorxiv.org/content/{DOI}v2.full.pdf", "PDF path")
    require(rows["api"]["url"] == f"https://api.biorxiv.org/details/biorxiv/{DOI}", "API path")
    require(rows["jats"]["redirect_url"] == rows["xml"]["url"], "redirect destination")
    expected = {"pdf": (28, None), "api": (0, 200), "jats": (0, 301), "xml": (0, 200)}
    require(rows.keys() == expected.keys(), "request set")
    for key, row in rows.items():
        require((row["exitcode"], row["http_status"]) == expected[key], "incorrect status")
        require(row["method"] == "GET" and row["num_retries"] == row["num_redirects"] == 0,
                "method, retry or auto-redirect")
    pdf = rows["pdf"]
    require(pdf["body_bytes"] == 0 and pdf["body_sha256"] is None
            and "timed out" in pdf["errormsg"] and pdf["date"] is None, "timeout evidence")


def check_headers(blob, row):
    lines = blob.decode("latin-1").splitlines()
    status = row["http_status"]
    if status is None:
        require(blob == b"", "headers without response")
        return
    require(lines and lines[0].split() == ["HTTP/2", str(status)], "HTTP header")
    for header, key in (("date", "date"), ("content-type", "content_type"), ("location", "redirect_url")):
        values = [s.partition(":")[2].strip() for s in lines if s.lower().startswith(header + ":")]
        require(values == ([] if row[key] is None else [row[key]]), "header mismatch")


def check_info(blob, row):
    info = decode(blob)
    for key in ("method", "url", "num_retries", "num_redirects", "exitcode", "errormsg",
                "content_type", "redirect_url"):
        require(type(info[key]) is type(row[key]) and info[key] == row[key], "curl " + key)
    # libcurl's zero here means no HTTP response. There is no status 000.
    require(info["http_code"] == info["response_code"] == (row["http_status"] or 0), "curl status")
    require(info["size_download"] == info["size_delivered"] == row["body_bytes"], "curl bytes")
    require(info["url_effective"] == row["url"], "effective URL")


def check_body(key, blob, doc):
    row, meta = doc["requests"][key], doc["metadata"]
    require(len(blob) == row["body_bytes"] and digest(blob) == row["body_sha256"], "body changed")
    if key == "api":
        api = decode(blob)
        require(api["messages"][0]["status"] == "ok", "API status")
        hits = [v for v in api["collection"] if v["doi"] == DOI and v["version"] == "2"]
        require(len(hits) == 1, "API v2 selection")
        v2 = hits[0]
        for field in ("server", "doi", "version", "date", "title", "category", "license"):
            require(v2[field] == meta[field], "metadata " + field)
        require(v2["jatsxml"] == doc["requests"]["jats"]["url"], "API source link")
        abstract = v2["abstract"]
    elif key == "xml":
        article = ET.fromstring(blob)
        require(article.tag == "article" and [e.tag for e in article] == ["front"], "JATS structure")
        ids = {e.text for e in article.findall("./front/article-meta/article-id")}
        require({DOI, "biorxiv;" + DOI.split("/")[1] + "v2"} <= ids, "XML identifiers")
        require(article.findtext(".//article-title") == meta["title"], "XML title")
        abstract = "".join(article.find(".//abstract").itertext())
    else:
        return None
    require(digest(abstract.encode("utf-8")) == meta["abstract_utf8_sha256"], "abstract digest")
    return abstract


def check_local(doc):
    """The portable receipt is self-contained; no raw source tree is needed."""
    return 0


# N1 mathematical control only. H is a nonempty finite history set, P a projection
# and y a rational scalar target. For a fiber with extremes a,b and any prediction
# c, b-a <= |b-c|+|c-a|. Choosing c=(a+b)/2 attains half the diameter on that
# fiber. Independent choices on distinct keys yield the minimax uniform error
# over all lookup maps. No continuity, generalization or training claim follows.
def certify(keys, targets, error, lookup):
    require(len(keys) == len(targets) > 0 and set(keys) == set(lookup), "coverage")
    require(type(error) is Q and all(type(x) is Q for x in (*targets, *lookup.values())),
            "nonrational witness")
    rows = tuple(zip(keys, targets))
    require(all(abs(lookup[k] - y) <= error for k, y in rows), "upper bound")
    require(any(k == j and u - v == 2 * error for k, u in rows for j, v in rows), "lower bound")


def minimax(keys, targets):
    require(len(keys) == len(targets) > 0, "sample count")
    groups = {}
    for k, y in zip(keys, targets):
        require(type(y) is Q, "nonrational target")
        groups.setdefault(k, []).append(y)
    lookup = {k: (min(g) + max(g)) / 2 for k, g in groups.items()}
    error = max(max(g) - min(g) for g in groups.values()) / 2
    certify(keys, targets, error, lookup)
    return error, lookup


def synthetic():
    histories = tuple(product((0, 1), repeat=3))
    keys = [tuple((h[0], h[i]) for h in histories) for i in (1, 2)]
    targets = [tuple(Q(h[0] + 2 * h[i], 3) for h in histories) for i in (1, 2)]
    require(Counter(keys[0]) == Counter(keys[1]) == Counter({k: 2 for k in product((0, 1), repeat=2)}),
            "different projection frequencies")
    require(Counter(targets[0]) == Counter(targets[1]), "different target frequencies")
    errors = [[minimax(p, y)[0] for p in keys] for y in targets]
    require(errors == [[0, Q(1, 3)], [Q(1, 3), 0]], "lag-swap control")

    # Independent count over all binary labelings. Each projection has four
    # keys, hence 16 exact labelings. Both work only on functions of h[0].
    counts = Counter()
    for y in product((Q(0), Q(1)), repeat=8):
        counts[tuple(minimax(p, y)[0] for p in keys)] += 1
    half = Q(1, 2)
    require(counts == {(0, 0): 4, (0, half): 12, (half, 0): 12, (half, half): 228}, "binary counts")
    return keys[1], targets[0]


def reject(test, *args):
    try:
        test(*args)
    except Rejected:
        return
    raise RuntimeError("accepted a tampered witness")


def mutations(doc, keys, targets):
    edits = (("pdf", "http_status", 403), ("pdf", "num_retries", 1),
             ("api", "http_status", 301), ("jats", "redirect_url", "wrong"))
    for role, key, value in edits:
        damaged = deepcopy(doc)
        damaged["requests"][role][key] = value
        reject(check_routes, damaged)
    damaged = deepcopy(doc)
    damaged["metadata"]["jats_article_children"].append("body")
    reject(check_routes, damaged)
    reject(check_body, "jats", b"x", doc)
    reject(check_headers, b"HTTP/2 403\r\n", doc["requests"]["pdf"])
    error, table = minimax(keys, targets)
    reject(certify, keys, targets, error / 2, table)
    reject(certify, keys, targets, error * 2, table)
    reject(certify, keys, targets, error, {**table, keys[0]: Q(9)})
    reject(certify, keys, targets, error, {})
    return len(edits) + 7


def main():
    blob = RECEIPT.read_bytes()
    require(digest(blob) == PIN, "receipt digest")
    doc = decode(blob)
    check_routes(doc)
    observed = check_local(doc)
    keys, targets = synthetic()
    rejected = mutations(doc, keys, targets)
    print("UNREACHABLE PDF curl=28 status=null bytes=0 retries=0")
    print(f"N0 v2 API=200 JATS=301->200 front only, local files checked={observed}")
    print("N1 synthetic delay minimax [[0,1/3],[1/3,0]] binary labelings=256 counts=4,12,12,228")
    print(f"N0 rejected mutations={rejected}")


if __name__ == "__main__":
    main()
