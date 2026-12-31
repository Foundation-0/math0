"""Compile a fresh executable, run deterministic walks, keep rank-first minima."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import csv
import os
import subprocess
import time

BASE = Path(__file__).resolve().parent
COLS = (
    "name,seed,steps2,steps3,r0,n0,r2,n2,flips2,plus2,reduced2,linear2,shears2,restarts2,"
    "lift,mod4_rank,cardinalities,nodes,seed_lift,initial_r3,initial_n3,r3,n3,integral,"
    "flips3,plus3,reduced3,linear3,shears3,restarts3"
).split(",")


def search(job):
    work, path, seed, steps2, steps3 = job
    prefix = work / f"{path.stem}-{seed}"
    dims = path.stem[2:5] if path.stem.startswith("MM") else "344" if path.stem=="oblique344" else "000"
    run = subprocess.run(
        [work / "walk", path, prefix, dims, str(seed), str(steps2), str(steps3)],
        capture_output=True, text=True,
    )
    if run.returncode:
        raise RuntimeError(f"{path.stem} {run.stderr}")
    record = [path.stem, str(seed), str(steps2), str(steps3)] + run.stdout.strip().split(",")
    stats = dict(zip(COLS, record, strict=True))
    timing = list(map(int, run.stderr.split()))
    return stats, timing, prefix


def candidates(stats, prefix):
    r0 = int(stats["r0"])
    yield "f2", int(stats["r2"]), int(stats["n2"]), prefix.with_suffix(".f2")
    if prefix.with_suffix(".lift").exists():
        yield "lift", int(stats["initial_r3"]), int(stats["initial_n3"]), prefix.with_suffix(".lift")
    if int(stats["r3"]) <= r0:
        yield "f3", int(stats["r3"]), int(stats["n3"]), prefix.with_suffix(".f3")
        if stats["integral"] == "1":
            yield "lift", int(stats["r3"]), int(stats["n3"]), prefix.with_suffix(".f3")


def main():
    with TemporaryDirectory(dir=BASE) as folder:
        work = Path(folder)
        subprocess.run(
            ["g++","-std=c++17","-O3","-march=native","-Wall","-Wextra",
             "main.cpp","-o",work / "walk"],
            env=dict(os.environ,TMPDIR=folder), check=True, cwd=BASE,
        )
        jobs = [(work,p,seed,s2,s3)
                for p in sorted((BASE / "seeds").glob("*.txt"))
                for seed,s2,s3 in [(7229,2000000,400000),(7311,6000000,1200000),
                                   (8231,8000000,1400000),(9011,12000000,2000000)]]
        started = time.monotonic_ns()
        with ThreadPoolExecutor(max_workers=4) as pool:
            results = list(pool.map(search,jobs))
        elapsed = time.monotonic_ns() - started
        totals = [sum(row) for row in zip(*(r[1] for r in results),strict=True)]
        print("walk_flips2 walk_flips3 summed_ns2 summed_ns3 total_ns")
        print(*totals, elapsed)
        best = {}
        with (BASE / "summary.csv").open("w",newline="") as out:
            writer = csv.DictWriter(out, fieldnames=COLS,lineterminator="\n")
            writer.writeheader()
            for stats, _, prefix in results:
                writer.writerow(stats)
                for field, rank, nnz, file in candidates(stats, prefix):
                    key = stats["name"]+"."+field
                    score = (rank, nnz)
                    if key not in best or score < best[key][0]:
                        best[key] = (score, stats["seed"], file)
        dst = BASE / "verified"
        dst.mkdir(exist_ok=True)
        with (BASE / "selected.csv").open("w",newline="") as out:
            w = csv.writer(out,lineterminator="\n")
            w.writerow(["file","rank","nnz","seed","walk_output","sha256"])
            for name, ((rank, nnz), seed, src) in sorted(best.items()):
                b = src.read_bytes()
                (dst / name).write_bytes(b)
                w.writerow([name,rank,nnz,seed,src.suffix[1:],sha256(b).hexdigest()])
                print(name,rank,nnz,seed)


if __name__ == "__main__":
    main()
