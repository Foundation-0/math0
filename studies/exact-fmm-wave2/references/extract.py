#!/usr/bin/env python3
"""Recreate the field-specific supplement. Requires the pinned raw files or curl."""
import argparse
import csv
import gzip
import hashlib
import io
import json
import math
import re
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent


def read_pin(path, digest, url):
    if not path.is_file():
        path.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run(["curl", "-fsSL", "--retry", "2", "-o", path, url], check=True)
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"Digest mismatch for {url}")
    return data


def extract(cache, mask_rows):
    pins = json.loads((HERE / "pins.json").read_bytes())
    results = {}

    def raw(source, path):
        item = pins[source]
        url = f"https://raw.githubusercontent.com/{item['repo']}/{item['commit']}/{path}"
        local = item["repo"].split("/")[1] + "_" + path.replace("/", "_")
        return read_pin(cache / local, item["files"][path], url).decode()

    def data(source, path):
        return json.loads(raw(source, path), parse_float=str)

    def offer(source, shape, field, rank):
        if isinstance(shape, str):
            shape = re.split("[x×]", shape)
        dims = tuple(sorted(map(int, shape)))
        if max(dims) > 32:
            return
        rank = int(rank)
        field = "T" if field == "ZT" else field
        if len(dims) != 3 or min(dims) < 1 or rank <= 0 or field not in ("T", "Z", "Q", "F2"):
            raise ValueError((source, dims, field, rank))
        if rank >= math.prod(dims):
            return
        # Each retained source is a direct report in the stated domain.
        key = dims, field
        results[key] = min(results.get(key, (rank, source)), (rank, source))

    for n in range(2, 33):
        for row in data("MMC", f"docs/catalog/d{n:02d}.json")["schemes"]:
            if row.get("commutative") or row.get("border_rank"):
                continue
            for field in ("F2", "Q", "Z"):
                if field in row["fields"]:
                    offer("MMC", row["format"], field, row["rank"])
            if row.get("zt"):
                offer("MMC", row["format"], "T", row["rank"])
    for field in ("F2", "Q", "Z"):
        key = f"docs/comparison/us-vs-fmm-vs-perminov-{field}.json"
        for row in data("MMC", key)["rows"]:
            for col in ("us_derived", "us_imported"):
                if row.get(col):
                    offer("MMC-comparison", row["format"], field, row[col])
    for row in data("MMC", "docs/cited-bounds.json")["entries"]:
        if "rank" in row and not row.get("commutative"):
            f = row["field"]
            offer("MMC-cited", row["format"], "Q" if f == "R/Q/Z" else f, row["rank"])
    fi = "references/catalogs/perminov-serendipitous-catalog.json"
    orig = data("MMC", "references/perminov-serendipitous-17-32.json")
    for row in data("MMC", fi)["entries"]:
        fmt = "x".join(map(str, row["format"]))
        if orig[fmt]["serendipitous_rank"] != row["rank"]:
            raise ValueError("Serendipitous rank mismatch")
        offer("MMC-Perminov", row["format"], row["field"], row["rank"])
    for source in ("Orly", "Paprzycki", "Kim", "MetaFlip", "Zelaya"):
        for row in data(source, "matmulcatalog-index.json")["schemes"]:
            offer(source, row["format"], row["class"], row["rank"])
    for row in csv.DictReader(io.StringIO(raw("kjhq", "records.tsv")), delimiter="\t"):
        f = "Z" if row["denominator_lcm"] == "1" else "Q"
        offer("kjhq", row["format"], f, row["ours"])
    for row in data("Zortex", "all_438_certified_manifest.json"):
        offer("Zortex", row["format"], row["ring"], row["new_rank"])
    full = raw("Zortex", "results/full-482-output.txt")
    for shape, rank, f in re.findall(r"RECORD_(\d+x\d+x\d+)_m(\d+)_(ZT?)\.json\.gz:", full):
        offer("Zortex", shape, f, rank)
    for row in csv.DictReader(io.StringIO(raw("MetaFlip", "index.tsv")), delimiter="\t"):
        offer("MetaFlip", row["shape"], "F2", row["rank"])
    for row in csv.DictReader(io.StringIO(raw("Putumbaka", "table.csv"))):
        for field in ("ZT", "Q", "Z"):
            offer("Putumbaka", row["format"], field, row[field])
    for row in data("Canli", "records.json"):
        offer("Canli", row["format"], "Q", row["rank"])
    for fmt, rank in re.findall(r"(\d+x\d+x\d+)_m(\d+)_ZT.json", raw("waydelyle", "SHA256SUMS")):
        offer("waydelyle", fmt, "T", rank)
    for fmt, rank in re.findall(r"^\| (\d+×\d+×\d+) \| [*]*(\d+)", raw("Witteveen", "README.md"), re.M):
        offer("Witteveen", fmt, "T", rank)
    for n, rank in re.findall(r"^\| (\d+) \| (\d+) \|", raw("LITA", "README.md"), re.M):
        offer("LITA", [n] * 3, "Q", rank)
    side = {"integer": "Z", "ternary": "T", "rational": "Q", "dyadic": "Q",
            "ks51": "Z", "55": "Z", "mod_2_166": "F2", "mod_2_167": "F2",
            "201": "Q", "201-balanced": "Q"}
    for path in ("README.md", "products/INDEX.md", "oblique/INDEX.md", "constructions/INDEX.md"):
        pattern = r"\((?:(?:schemes|large|products|oblique|constructions)/)?(\d+x\d+x\d+)_(\d+)_([\w-]+)\)"
        for shape, rank, tag in re.findall(pattern, raw("Sidebottom", path)):
            offer("Sidebottom", shape, side[tag], rank)
    for path in ("results.csv", "derived.csv", "astra-research/branches/astra-C/C-FMM-17-closure-changes.csv"):
        for row in csv.DictReader(io.StringIO(raw("Zer0", path))):
            if "new_closure" in row:
                offer("Zer0-C17", row["shape"], "Q", row["new_closure"])
            else:
                offer("Zer0", row["format"], "Q", row["products"])
    for row in mask_rows:
        if row["value"] == "1":
            offer("Zer0-" + row["branch"], row["format"], "Q", row["rank"])
    # See the linked archive notes. Also include the unconfirmed PR 1 line.
    offer("Zer0-A255", "7x7x9", "T", 313)
    offer("Zer0", "8x8x8", "T", 336)
    offer("Zer0", "8x12x12", "Z", 720)
    offer("avecvu", "4x11x16", "Z", 477)
    report = json.loads((HERE / "search.json").read_bytes())
    for r in report["compxed_PR1"]["claims"]:
        offer("Paprzycki-PR1", r["format"], r["field"], r["rank"])
    for row in csv.DictReader(io.StringIO(raw("Stapleton", "experiments/impact_pack_2026/packets/lille_fmm_71_unbeaten/lille_71_world_records.csv"))):
        offer("Stapleton", [row[i] for i in "abc"], "T" if row["ring"].startswith("Z_T") else "Q", row["omega_rank"])
    for row in data("Tilloy", "catalogue.json"):
        if int(row["n"]) <= 32:
            offer("Tilloy", [int(row["n"])] * 3, row["field"], row["rank"])
    for fmt, r in (("4x12x17", 554), ("4x17x22", 981), ("5x7x25", 617), ("6x16x19", 1152),
                   ("6x8x24", 750), ("6x12x17", 780), ("7x7x22", 736)):
        offer("verifyhash", fmt, "Q", r)
    for key in pins:
        for path in pins[key]["files"]:
            raw(key, path)

    out = io.StringIO()
    writer = csv.writer(out, lineterminator="\n")
    writer.writerow(["format", "field", "rank", "source"])
    for (dims, f), (r, source) in sorted(results.items()):
        # Other columns can be derived without storing duplicate rows.
        if any(results.get((dims, f1), (10**9,))[0] <= r for f1 in
               {"T": (), "Z": ("T",), "Q": ("T", "Z"), "F2": ("T", "Z")}[f]):
            continue
        writer.writerow(["x".join(map(str, dims)), f, r, source])
    return out.getvalue().encode()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("cache", type=Path)
    args = p.parse_args()
    rows = list(csv.DictReader(io.StringIO(gzip.decompress((HERE / "mask-screen.csv.gz").read_bytes()).decode())))
    computed = extract(args.cache, rows)
    if computed != (HERE / "records.csv").read_bytes():
        raise ValueError("Comparison does not match")
    print("PASS", hashlib.sha256(computed).hexdigest(), "records.csv")


if __name__ == "__main__":
    main()
