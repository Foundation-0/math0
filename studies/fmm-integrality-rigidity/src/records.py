"""Regenerate the sourced comparison using read-only pinned GitHub API requests."""

import csv
import hashlib
import json
import re
import subprocess
import sys


def fetch(repo, revision, path, digest):
    data = subprocess.check_output(
        [
            "gh",
            "api",
            f"repos/{repo}/contents/{path}?ref={revision}",
            "-H",
            "Accept: application/vnd.github.raw+json",
        ]
    )
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"unexpected contents for {path}")
    return data.decode()


def main():
    table = fetch(
        "dronperminov/fastmatrixmultiplication",
        "acc86862eef69fc63df4fdbf93be3dc3d5bf0b0c",
        "docs/ranks.md",
        "6c8ba687e8508ab2f8a80facb5e836b1f0327e9526ec2a198307fdaea2820852",
    )
    lille = fetch(
        "sedoglavic/fmm_digest",
        "292ac448da19ffbcaa4df8a9a425dc78834e2d5a",
        "fmm_sota.json",
        "64312c7db688ea084b446eade64a13953d83494409d58bef0a34955343730e46",
    )
    coverage = fetch(
        "solven-eu/matmulcatalog",
        "73860ff57aad086463310d25fcd7cefd36b3f1ff",
        "generated/COVERAGE.md",
        "2b471d342e80981685775999e7c626f64f377489c211b8340fcca5471d9ab447",
    )
    names = subprocess.check_output(
        [
            "gh",
            "api",
            "repos/jakobmoosbauer/flips/git/trees/e31a0a0f0d2577cee5da047ca7dcae0c61992e40?recursive=1",
            "--jq",
            ".tree[].path",
        ],
        text=True,
    ).splitlines()
    known = {
        "x".join(map(str, e["format"])): e["rank"] for e in json.loads(lille)["entries"]
    }
    ranks = {}
    for row in table.splitlines():
        if row.startswith("|") and "x" in row:
            f, *values = [x.strip(" `") for x in row.split("|")[1:5]]
            ranks[f] = list(map(int, values))
    targets = "245 255 256 266 268 277 336 337 338 345 346 347 355 444 445 455".split()
    if any(
        z > q and z <= 80 and f.replace("x", "") not in targets
        for f, (z, _, q) in ranks.items()
    ):
        raise ValueError("missed a ternary gap")
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(
        "format Perminov_ZT Perminov_Z Perminov_Q Lille coverage_F2 best_ZT best_Z best_Q best_F2".split()
    )
    for s in targets:
        f = "x".join(s)
        t, z, q = ranks[f]
        match = re.search("⟨" + ",".join(s) + r"⟩.*?✓ (\d+)", coverage)
        if not match:
            raise ValueError(f)
        binary = int(match[1])
        extra = [
            int(x.split("-")[1])
            for x in names
            if re.fullmatch("solutions/" + s + r"-\d+-mod2\.(exp|m)", x)
        ]
        if q != known[f]:
            raise ValueError("digest discrepancy")
        writer.writerow([f, t, z, q, known[f], binary, t, z, q, min(z, binary, *extra)])


if __name__ == "__main__":
    main()
