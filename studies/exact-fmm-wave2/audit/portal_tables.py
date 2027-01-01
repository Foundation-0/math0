#!/usr/bin/env python3
"""Portal and open pull-request census for Wave 2. Single-threaded, standard library + gh and git."""
import argparse
import csv
import gzip
import hashlib
import io
import itertools
import json
import math
import re
import subprocess
import time
import urllib.request
from datetime import datetime, timezone
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
PERM = "dronperminov/FastMatrixMultiplication"
HE = "heht24-cyber/fmm-oblique-records"
DIGEST = "sedoglavic/fmm_digest"
ZORTEX = "ZortexHQ/fast-matrix-multiplication-certificates"
ZORTEX_REV = "143c205c9b583a75407a618b272f5ed58002829a"
KJHQ_REV = "610bd511a8fc3a25fd211d89ee2ceb70c70fc617"
FLIP_REV = "1ab814b34a592ee8fd4a7dac1ac174c1d8baca69"
LILLE = "https://fmm.univ-lille.fr/"
FIELDS = ("ZT", "Z", "Q", "F2")
TYPES = {"ZT": FIELDS, "Z": ("Z", "Q", "F2"), "Q": ("Q",), "F2": ("F2",)}
UNTAGGED = ("lille", "digest", "pr1", "pr2", "pr3")
SOURCES = ("perminov_ZT", "perminov_Z", "perminov_Q", "odd_F2", "he_Q", *UNTAGGED,
           "zortex_ZT", "zortex_Z", "zortex_Q", "kjhq_Z")


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def shapes(maximum):
    return itertools.combinations_with_replacement(range(2, maximum + 1), 3)


def shape(dims):
    if isinstance(dims, str):
        dims = dims.split("x")
    d = tuple(sorted(map(int, dims)))
    require(len(d) == 3 and 2 <= d[0] <= d[2] <= 32, d)
    return d


def parse(data):
    # Coefficients are integers or exact fractions. Ignore exponent and timing fields.
    return json.loads(data, parse_float=str)


def paths(data):
    tree = parse(data)
    require(not tree["truncated"], "GitHub truncated tree")
    return {r["path"] for r in tree["tree"] if r["type"] == "blob"}


def extract(data):
    rows = {d: {} for d in shapes(32)}
    counts = {}

    def add(d, key, value):
        d = shape(d)
        row = rows[d]
        require(key in SOURCES and 0 < int(value) <= math.prod(d), (key, value, d))
        row[key] = min(row.get(key, int(value)), int(value))

    status = parse(data["status"])
    docs = {}
    for line in data["perminov"].decode().splitlines():
        parts = [s.strip(" *`") for s in line.split("|")]
        if len(parts) > 5 and re.fullmatch(r"\d+x\d+x\d+", parts[1]):
            name = parts[1]
            require(name not in docs, name)
            docs[name] = dict(zip(("ZT", "Z", "Q"), map(int, parts[2:5])))
    require(set(docs) == set(status) and set(map(shape, docs)) == set(shapes(16)), "rank coverage")
    files = paths(data["perminov_tree"])
    counts["perminov_file_count"] = len(files)
    n = 0
    for name, entry in status.items():
        minima = {"ZT": 10**9, "Z": 10**9, "Q": 10**9}
        for field, schemes in entry["schemes"].items():
            for r in schemes:
                require(r["source"] in files and r["values"], (name, r["source"]))
                n += 1
                for f in TYPES[field]:
                    if f in minima:
                        minima[f] = min(minima[f], r["rank"])
                if field == "Q" and all(Fraction(v).denominator % 2 for v in r["values"]):
                    add(name, "odd_F2", r["rank"])
        require(minima == entry["ranks"] == docs[name], ("Perminov disagreement", name, minima))
        for f, rank in minima.items():
            add(name, "perminov_" + f, rank)
    counts["status_schemes"] = n
    # Independently catch any smaller rank labels in the results tree, even if outside status.
    labelled = 0
    for path in sorted(files):
        if path.startswith("schemes/results/") and path.endswith((".m", ".json")):
            match = re.search(r"/(\d+x\d+x\d+)_m(\d+)_(?:.*_)?(ZT|Z|Q)[_.]", path)
            require(match, path)
            name, rank, field = match.groups()
            require(int(rank) >= docs[name][field], ("unindexed result", path))
            labelled += 1
    counts["labelled_results"] = labelled
    he = parse(data["he"])
    require(len(he["records"]) == he["total_undominated_records"], "He coverage")
    require({r["file"] for r in he["records"]} ==
            {p for p in paths(data["he_tree"]) if p.endswith(".json.gz")}, "He tree mismatch")
    for r in he["records"]:
        require(r["denominator"] % 2 == 0, "review He non-even denominator")
        add(r["format"], "he_Q", r["rank"])
    index = re.findall(rb'<tr id="(\d+x\d+x\d+)" .*?fast_tensor_rank"><a [^>]*>(\d+)</a>', data["lille"])
    require(len(index) == len(rows) - 30, "Lille incomplete index")
    for d, rank in index:
        add(d.decode(), "lille", rank)
    for key in ("digest", "pr1", "pr2", "pr3"):
        entries = parse(data[key])["entries"]
        require(len(entries) == len(rows) == len({shape(e["format"]) for e in entries}), key)
        for e in entries:
            add(e["format"], key, e["rank"])
    # Include all 499 published Zortex filenames, including 61 extra ternary variants.
    zfiles = parse(data["zortex_files"])["files"]
    zcount = 0
    for name in zfiles:
        if name.startswith("schemes_all_438/"):
            match = re.fullmatch(r"schemes_all_438/RECORD_(\d+x\d+x\d+)_m(\d+)_(ZT|Z|Q)\.json\.gz", name)
            require(match, name)
            d, rank, field = match.groups()
            add(d, "zortex_" + field, rank)
            zcount += 1
    main = parse(data["zortex"])
    require(zcount == 499 and len(main) == 438, "Zortex coverage")
    for e in main:
        require(e["file"] in zfiles and rows[shape(e["format"])]["zortex_" + e["ring"]] == e["new_rank"],
                ("Zortex manifest disagreement", e["file"]))
    # PR 3 uses a Q label even for its integral certificate. Inspect its coefficient alphabet.
    proposed = list(csv.DictReader(io.StringIO(data["kjhq"].decode()), delimiter="\t"))
    require(len(proposed) == 25, "kjhq records")
    for e in proposed:
        d, rank = shape(e["format"]), int(e["ours"])
        require(rows[d]["pr3"] == rank, ("PR 3 witness rank", d))
        if int(e["denominator_lcm"]) % 2:
            decoded = gzip.decompress(data["kjhq_z"])
            require(digest(decoded) == e["sha256_of_json"], ("kjhq scheme digest", d))
            cert = parse(decoded)
            require(shape(cert["n"]) == d and cert["m"] == rank, "kjhq metadata")
            require(all(type(x) is int for f in "uvw" for row in cert[f + "_sparse"]
                        for i, x in row), "kjhq coefficients")
            add(d, "kjhq_Z", rank)
    for d, r in rows.items():
        require(("lille" in r) == (d[:2] != (2, 2) or d[2] == 2), "Lille omission")
        for key in list(r):
            # Untyped claims enter the rational comparison conservatively.
            source_domain = "Q" if key in UNTAGGED else key.split("_")[-1]
            for field in TYPES[source_domain]:
                r[field] = min(r.get(field, r[key]), r[key])
    return rows, counts


def table(rows, maximum):
    buf = io.StringIO()
    w = csv.writer(buf, lineterminator="\n")
    w.writerow(("m", "n", "p", *FIELDS, *SOURCES))
    for d in shapes(maximum):
        w.writerow((*d, *(rows[d].get(k, "") for k in (*FIELDS, *SOURCES))))
    return buf.getvalue().encode()


def additions(data):
    buf = io.StringIO()
    w = csv.writer(buf, lineterminator="\n")
    w.writerow(("m", "n", "p", "rank", "domain", "reduced", "naive", "U", "V", "W", "source"))
    for line in data["additions"].decode().splitlines():
        parts = [s.strip(" *`") for s in line.split("|")]
        if len(parts) >= 8 and re.fullmatch(r"\d+x\d+x\d+", parts[1]):
            red = re.fullmatch(r"\[(\d+)\]\(\.\./(.*)\)", parts[4])
            terms = [int(n) for n in parts[6].split("/")]
            require(red and len(terms) == 3 and sum(terms) == int(red[1]), line)
            w.writerow((*shape(parts[1]), parts[2], parts[3], red[1], parts[5], *terms, red[2]))
    return buf.getvalue().encode()


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def utc():
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def request(url):
    if url.startswith("https://api.github.com/"):
        return subprocess.check_output(["gh", "api", url], stderr=subprocess.PIPE, timeout=90), None
    if url.endswith(".git"):
        return subprocess.check_output(["git", "ls-remote", url, "HEAD", "refs/heads/*",
                                        "refs/pull/*/head"], timeout=90), None
    with urllib.request.urlopen(url, timeout=90) as response:
        return response.read(), response.headers.get("Last-Modified")


def fetch(url):
    for i in range(3):
        try:
            return request(url)
        except (OSError, subprocess.SubprocessError) as exc:
            if i == 2:
                raise ValueError("failed to fetch " + url) from exc
            time.sleep(2 ** i)


def census():
    census_rows = {}
    receipts = []

    def query(url):
        raw, _ = fetch(url)
        receipts.append({"utc": utc(), "url": url, "sha256": digest(raw), "bytes": len(raw)})
        return raw

    for repo in [HE, PERM, DIGEST]:
        prefix = f"https://api.github.com/repos/{repo}/"

        def paged(resource):
            sep = "&" if "?" in resource else "?"
            for page in itertools.count(1):
                url = prefix + resource + sep + f"per_page=100&page={page}"
                chunk = parse(query(url))
                require(isinstance(chunk, list), url)
                yield from chunk
                if len(chunk) < 100:
                    return

        def when(sha):
            return parse(query(prefix + "git/commits/" + sha))["committer"]["date"]

        branches = {r["name"]: r["commit"]["sha"] for r in paged("branches")}
        pulls = list(paged("pulls?state=open"))
        refs = {r: sha for sha, r in (line.split() for line in query(
            f"https://github.com/{repo}.git").decode().splitlines())}
        require({r[11:]: sha for r, sha in refs.items() if r.startswith("refs/heads/")} == branches,
                f"API/git disagree for {repo}")
        require(len(branches) == 1 and list(branches.values()) == [refs["HEAD"]],
                f"additional branch in {repo}, inspect before comparison")
        prmeta = {}
        for p in pulls:
            number = p["number"]
            head = p["head"]["sha"]
            require(p["state"] == "open" and refs[f"refs/pull/{number}/head"] == head,
                    f"PR ref mismatch {repo}#{number}")
            files = [{"name": f["filename"], "status": f["status"], "additions": f["additions"],
                      "deletions": f["deletions"]} for f in paged(f"pulls/{number}/files")]
            prmeta[str(number)] = {
                "head": head, "base": p["base"]["sha"], "branch": p["head"]["ref"],
                "head_repo": p["head"]["repo"]["full_name"], "title": p["title"],
                "url": p["html_url"], "commit_utc": when(head), "updated_utc": p["updated_at"],
                "changed_files": files, "body_sha256": digest((p["body"] or "").encode()),
            }
        census_rows[repo] = {"head": refs["HEAD"], "branches": branches,
                             "commit_utc": when(refs["HEAD"]), "open": prmeta}
    return {"repositories": census_rows, "receipts": receipts}


def source_urls(metadata):
    repos = metadata["repositories"]

    def raw(repo, path, rev=None):
        rev = rev or repos[repo]["head"]
        return f"https://raw.githubusercontent.com/{repo}/{rev}/{path}"

    def tree(repo):
        return f"https://api.github.com/repos/{repo}/git/trees/{repos[repo]['head']}?recursive=1"

    for repo, expected in [(HE, {"1"}), (PERM, set()), (DIGEST, {"1", "2", "3"})]:
        require(set(repos[repo]["open"]) == expected, "open PR set changed, review " + repo)
    hepr = repos[HE]["open"]["1"]
    require({f["name"] for f in hepr["changed_files"]} == {"verify_all.py", "test_load_scheme.py"},
            "review new He PR files")
    urls = {
        "lille": LILLE, "he": raw(HE, "results_summary.json"), "he_tree": tree(HE),
        "he_paper": raw(HE, "paper.tex"),
        "he_pr1": raw(HE, "results_summary.json", hepr["head"]),
        "perminov": raw(PERM, "docs/ranks.md"), "status": raw(PERM, "schemes/status.json"),
        "perminov_tree": tree(PERM), "additions": raw(PERM, "docs/additions.md"),
        "packed": raw(PERM, "src/schemes/scheme_bit_packed.py"),
        "grouping": raw(PERM, "src/entities/serendipitous_product_builder.py"),
        "ternary": raw(PERM, "src/lifting/ternary_solver.py"),
        "digest": raw(DIGEST, "fmm_sota.json"),
        "zortex": raw(ZORTEX, "all_438_certified_manifest.json", ZORTEX_REV),
        "zortex_files": raw(ZORTEX, "MANIFEST_SHA256.json", ZORTEX_REV),
        "kjhq": raw("kjhq/fmm-flip-records", "records.tsv", KJHQ_REV),
        "kjhq_z": raw("kjhq/fmm-flip-records", "schemes/6x16x23_m1350_Q.json.gz", KJHQ_REV),
        "sandwich": raw("dronperminov/ternary_flip_graph", "src/sandwich_flip_optimizer.cpp", FLIP_REV),
        "binary_lift": raw("dronperminov/ternary_flip_graph", "src/lift/binary_lifter.cpp", FLIP_REV),
    }
    for k, pr in sorted(repos[DIGEST]["open"].items()):
        require([f["name"] for f in pr["changed_files"]] == ["fmm_sota.json"], "review digest PR " + k)
        urls["pr" + k] = raw(DIGEST, "fmm_sota.json", pr["head"])
        if pr["base"] != repos[DIGEST]["head"]:
            urls["base" + k] = raw(DIGEST, "fmm_sota.json", pr["base"])
    return urls


def evidence(directory, live):
    if live:
        metadata = census()
        metadata["sources"] = {}
    else:
        metadata = parse((directory / "pins.json").read_bytes())
    data = {}
    for key, url in source_urls(metadata).items():
        if not live and key == "lille":
            blob = gzip.decompress((directory / "lille.html.gz").read_bytes())
        else:
            blob, modified = fetch(url)
        if live:
            pin = {"url": url, "utc": utc(), "bytes": len(blob), "sha256": digest(blob)}
            if key == "lille":
                pin["last_modified"] = modified
                pin["version"] = re.search(rb"version:([a-f0-9]{40})", blob)[1].decode()
                (directory / "lille.html.gz").write_bytes(gzip.compress(blob, mtime=0))
            metadata["sources"][key] = pin
        pin = metadata["sources"][key]
        require(url == pin["url"] and len(blob) == pin["bytes"] and digest(blob) == pin["sha256"],
                "source changed " + key)
        data[key] = blob
    require(data["he"] == data["he_pr1"], "He PR changes summary")
    require(digest(data["zortex"]) == parse(data["zortex_files"])["files"]["all_438_certified_manifest.json"],
            "Zortex manifest")
    rows, stats = extract(data)
    for k in "123":
        base = {shape(e["format"]): e["rank"] for e in parse(data.get("base" + k, data["digest"]))["entries"]}
        p = "pr" + k
        stats[p + "_vs_pr_base"] = sum(r[p] < base[d] for d, r in rows.items())
        stats[p + "_vs_digest"] = sum(r[p] < r["digest"] for r in rows.values())
    outputs = {"ranks.csv": table(rows, 24), "ranks32.csv.gz": table(rows, 32), "additions.csv": additions(data)}
    if live:
        metadata["statistics"] = stats
        metadata["tables_sha256_uncompressed"] = {k: digest(v) for k, v in outputs.items()}
        for path, buf in outputs.items():
            (directory / path).write_bytes(gzip.compress(buf, mtime=0) if path.endswith(".gz") else buf)
        (directory / "pins.json").write_text(json.dumps(metadata, sort_keys=True, indent=2) + "\n")
    else:
        require(stats == metadata["statistics"], "stats mismatch")
        for path, buf in outputs.items():
            require(digest(buf) == metadata["tables_sha256_uncompressed"][path], "extraction " + path)


def check(directory):
    metadata = parse((directory / "pins.json").read_bytes())
    require(set(source_urls(metadata)) == set(metadata["sources"]), "source coverage")
    for path, checksum in metadata["tables_sha256_uncompressed"].items():
        blob = (directory / path).read_bytes()
        if path.endswith(".gz"):
            blob = gzip.decompress(blob)
        require(digest(blob) == checksum, "table hash mismatch " + path)
    require(digest(gzip.decompress((directory / "lille.html.gz").read_bytes())) ==
            metadata["sources"]["lille"]["sha256"], "archived Lille hash")
    with gzip.open(directory / "ranks32.csv.gz", "rt", newline="") as stream:
        rows = {}
        for r in csv.DictReader(stream):
            d = tuple(int(r[x]) for x in "mnp")
            require(d not in rows, "duplicate row")
            rows[d] = {k: int(v) for k, v in r.items() if k not in ("m", "n", "p") and v}
            for f in FIELDS:
                ranks = [int(r[k]) for k in SOURCES if r[k] and
                         f in TYPES["Q" if k in UNTAGGED else k.split("_")[-1]]]
                require(rows[d].get(f) == min(ranks, default=None), ("bad minimum", d, f))
    require(list(rows) == list(shapes(32)), "missing or out-of-order entries")
    require(table(rows, 24) == (directory / "ranks.csv").read_bytes(), "24 projection")
    print("PASS portal census |", len(rows), "formats through 32 |", len(list(shapes(24))), "through 24")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--live", type=Path, metavar="NEW_DIRECTORY", help="collect a fresh census")
    mode.add_argument("--refetch", action="store_true", help="reproduce tables at pinned Git revisions")
    mode.add_argument("--check-heads", action="store_true", help="check for changes to branches, PRs, Lille")
    args = parser.parse_args()
    directory = args.live or HERE
    if args.live:
        directory.mkdir(parents=True, exist_ok=False)
    if args.live or args.refetch:
        evidence(directory, bool(args.live))
    check(directory)
    if args.check_heads:
        pins = parse((directory / "pins.json").read_bytes())
        require(census()["repositories"] == pins["repositories"], "branch or PR census changed")
        require(digest(fetch(LILLE)[0]) == pins["sources"]["lille"]["sha256"], "Lille changed")
        print("PASS portal heads and Lille", utc())


if __name__ == "__main__":
    main()
