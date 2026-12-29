"""Realize the two sharper Q bounds from recursive closure over the new files."""

from pathlib import Path
import json, gzip, runpy

ROOT = Path(__file__).resolve().parent
lib = runpy.run_path(str(ROOT / "wave.py"))
R = ROOT / "results"


def main():
    plans = []
    for m, r in [(13, 1550), (16, 1875)]:
        key = f"2x11x{m}Q"
        path = f"schemes/11x{m}x18_Q_r{r}.json.gz"
        main = json.loads(gzip.decompress((ROOT / path).read_bytes()))
        terms = main["terms"]
        for t in terms:
            for row in t[1:]:
                for pair in row:
                    i, j = divmod(pair[0], 18)
                    pair[0] = 20 * i + j
        for tri in lib["BLOCK"][key]:
            # Cycle (2,11,m) trace edges to (11,m,2). Embed the last two outputs.
            u, v, w = [[[i, x] for i, x in enumerate(z) if x] for z in tri]
            yy = [[20 * (i // 2) + 18 + i % 2, x] for i, x in w]
            zz = sorted([[20 * (i % 11) + 18 + i // 11, x] for i, x in u])
            terms.append([v, yy, zz])
        rank = len(terms)
        out = f"schemes/11x{m}x20_Q_r{rank}.json.gz"
        lib["dump"](
            ROOT / out, dict(shape=[11, m, 20], field="Q", terms=terms, rank=rank)
        )
        plans.append(dict(file=out, key=key, source=path, rank=rank))
    lib["dump"](R / "stitch.json", plans)


if __name__ == "__main__":
    main()
