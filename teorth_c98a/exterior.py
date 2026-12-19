"""Audit the inherited exterior bounds, or regenerate their angular transcripts."""

from argparse import ArgumentParser
from fractions import Fraction as Q
from hashlib import sha256
from io import BytesIO
from itertools import groupby
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
from urllib.request import urlopen
from zipfile import ZipFile

ALS = ("https://raw.githubusercontent.com/Alswek123/no-three-in-line-ordered-sweeps/"
       "6f3ba42d80ff699ed89c235f805bc44698fad0d1/")
GU = ("https://raw.githubusercontent.com/FireflySentinel/optimization-constants-llm-experiment/"
      "c9a9682a9bdf9cbc73a839953d35ef35eee84a81/no-three-in-line/replay96.log")
ARCHIVE = "C98a Planar No Three in Line World Record and Lean 4 Archive v1.zip"
ZEN = "https://zenodo.org/api/records/25248575/files/" + ARCHIVE.replace(" ", "%20") + "/content"
PINS = {
    "replay96.log": "604063dfc2f7accbf1bcaac2d8c61250077c9dd422489ada31649020c358a282",
    "v96.dat": "ef71152a939fad489ba86d605464966d45562c4fd32259003a35aa72ca5f962f",
    "angular96.txt": "634789bae66fb1c5b20808104fa7f43250bcee2a0db3c408c2441659d3086e3c",
    "fast.cpp": "ba5ad358ecf7fd9889237fdc796942e44f50e3b7db8a48a11134dd9576f9310b",
    ARCHIVE: "40981babd20eceb4f47e77527ae706db5159ce365f1dffc61cb973ef62b5bc8d",
}
T0 = 1_900_000


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def source(name, cache):
    path = cache / name if cache else None
    if path and path.is_file():
        data = path.read_bytes()
    else:
        url = {ARCHIVE: ZEN, "replay96.log": GU}.get(name, ALS + name)
        with urlopen(url, timeout=60) as src:
            data = src.read()
        if path:
            path.parent.mkdir(parents=True, exist_ok=True)
    require(sha256(data).hexdigest() == PINS[name], name)
    if path and not path.is_file():
        path.write_bytes(data)
    return data


def check_accumulators(h, t):
    """Gu, Appendix A.5. Bound the mixed differences at every clock threshold."""
    order = sorted((max(t[i][j], t[i+1][j], t[i][j+1], t[i+1][j+1]), i, j)
                   for i in range(96) for j in range(96))
    corner = [[0]*97 for _ in range(97)]
    norm = largest = 0
    for _, cells in groupby(order, key=lambda c: c[0]):
        for _, i, j in cells:
            for x in (i, i+1):
                for y in (j, j+1):
                    norm -= abs(corner[x][y])
                    corner[x][y] += h[i][j] if (x-i) == (y-j) else -h[i][j]
                    norm += abs(corner[x][y])
        largest = max(largest, norm)
    require(largest < 300000000, "corner norm")
    bound = 16*largest*2*96*512*16384 + 2*sum(map(sum, h))*3*512*32767*8
    require(bound < 2**63, "endpoint accumulator")
    print("Maximum corner norm", largest, "accumulator bound", bound)


def check_tables(first, second):
    def unpack(raw, total):
        rows = [list(map(int, line.split())) for line in raw.splitlines()]
        require(rows[0] == [96], "header")
        h, t = rows[1:97], rows[97:]
        for matrix, n in ((h, 96), (t, 97)):
            require(len(matrix) == n and all(len(r) == n for r in matrix), "dimensions")
            require(list(map(tuple, matrix)) == list(zip(*matrix)), "transpose")
        require(sum(map(sum, h)) == total and all(0 <= e <= 800000 for r in h for e in r),
                "heights")
        return h, t

    h, t = unpack(first, 1445069063)
    g, u = unpack(second, 1445165795)
    require(t == u and max(abs(x) for row in t for x in row) <= 3000000, "clock")
    check_accumulators(h, t)
    check_accumulators(g, u)
    changes = []
    roots = 0
    d = 16
    for i in range(96):
        for j in range(96):
            a, b, c, e = t[i][j], t[i+1][j], t[i][j+1], t[i+1][j+1]
            require(a != e or (a != b and a != c), "constant triangle")
            require(max(a, b, c, e) - min(a, b, c, e) <= 150000, "time oscillation")
            if h[i][j] != g[i][j]:
                changes.append(min(a, b, c, e))
            if j < i or max(a, b, c, e) < T0:
                continue
            # Exact d*tau on the (d+1)^2 vertices of this cell.
            grid = [[d*a + (b-a)*x + (c-a)*y + (a+e-b-c)*min(x, y)
                     for y in range(d+1)] for x in range(d+1)]
            for x in range(d):
                for y in range(x if i == j else 0, d):
                    diagonal = max(grid[x][y], grid[x+1][y+1])
                    roots += max(diagonal, grid[x][y+1]) >= d*T0
                    if i < j or x < y:
                        roots += max(diagonal, grid[x+1][y]) >= d*T0
    require(len(changes) == 299 and min(changes) == 1901028 > T0, "tail invariance")
    require(roots == 88414, "tail roots")
    print("Clock unchanged across 299 changed cells, minimum changed time", min(changes))
    return roots


def check_transcript(raw, roots, tail, factor):
    lines = raw.decode("ascii").splitlines()
    stages = 5 if tail else 6
    require(len(lines) == 2*stages + 2, "transcript size")
    visits = leaves = 0
    expected = roots
    largest = Q(0)
    for i in range(stages):
        d, n = 16 << i, min(16384, 2560 << i)
        count = int(lines[2*i+1].split()[-1])
        require(lines[2*i+1] == f"D {d} N {n} count {count}", "mesh")
        # In the tail, children wholly below T0 are handled by the first sweep.
        if tail and i:
            require(0 < count <= expected, "tail children")
        else:
            require(count == expected, "triangles")
        fields = lines[2*i+2].split()
        require(fields[:8:2] == ["accepted", "max", "digest", "remaining"], "scores")
        good, v, digest, left = map(int, fields[1:8:2])
        require(0 < good <= count and good+left == count and 0 <= digest < 2**64,
                "subdivision totals")
        require(0 < 303964*v < n*10**18, "published cutoff")
        risk = factor * Q(v, n*10**12)
        require(risk < 1, "exterior coefficient")
        largest = max(largest, risk)
        visits += count
        leaves += good
        expected = 4*left
        print(f"D={d} bins={n} max={v} margin>{(1-risk)*10**20//1}/10^20")
    require(not expected and lines[-1] == f"PASS triangles {visits} leaves {leaves}", "last level")
    print("Published visits", visits, "accepted", leaves)
    return largest


def regenerate(cpp, table, options, transcript, args):
    with TemporaryDirectory() as directory:
        work = Path(directory)
        (work / "check.cpp").write_bytes(cpp)
        (work / "table.dat").write_bytes(table)
        run([args.cxx, "-std=c++20", "-O3", "-ftrapv", "-pthread", "check.cpp", "-o", "check"],
            cwd=work, check=True)
        proc = run(["./check", "table.dat", *options, str(args.threads), "16", "2560", "512"],
                   cwd=work, check=True, capture_output=True)
        rows = [line.partition(b" elapsed ")[0] for line in proc.stdout.splitlines()]
        require(rows == transcript.splitlines(), "regenerated transcript mismatch")
        print("Regenerated every score digest and maximum")


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--cache", type=Path)
    p.add_argument("--scale", type=Q, default=Q(100000000942659, 10**14))
    p.add_argument("--regenerate", choices=["all", "tail"])
    p.add_argument("--threads", type=int, default=3)
    p.add_argument("--cxx", default="c++")
    args = p.parse_args()
    require(args.scale > 0 and 1 <= args.threads <= 64, "parameters")
    first = source("v96.dat", args.cache)
    old_log = source("angular96.txt", args.cache)
    gu = source("replay96.log", args.cache)
    require([x.partition(b" elapsed ")[0] for x in gu.splitlines()] == old_log.splitlines(),
            "Gu replay transcript")
    with ZipFile(BytesIO(source(ARCHIVE, args.cache))) as archive:
        second = archive.read("data/v96_c98a_record.dat")
        new_log = archive.read("data/tail_cert_1900k.log")
        tail_code = archive.read("verifiers/fast_tail.cpp")
    require(sha256(second).hexdigest() ==
            "f1a6d53554df77e30b2fc91056174dcd0058b105259b0fb18fa77b19f2109a8c", "patch table")
    roots = check_tables(first, second)

    # Alternating sums in Machin's identity bound pi on both sides.
    def terms(q, n):
        return sum(Q((-1)**j, (2*j+1)*q**(2*j+1)) for j in range(n))

    lower = 16*terms(5, 20) - 4*terms(239, 9)
    upper = 16*terms(5, 21) - 4*terms(239, 10)
    require(0 < lower < upper and upper-lower < Q(1, 10**27), "pi")
    factor = 3*(args.scale * Q(100000073, 10**8) / lower)**2
    a = check_transcript(old_log, (96*16)**2, False, factor)
    b = check_transcript(new_log, roots, True, factor)
    print("Largest inherited upper bound", max(a, b))
    if args.regenerate == "all":
        regenerate(source("fast.cpp", args.cache), first, [], old_log, args)
    if args.regenerate:
        regenerate(tail_code, second, [str(T0)], new_log, args)
    print("Regenerated sweeps", args.regenerate or "none")


if __name__ == "__main__":
    main()
