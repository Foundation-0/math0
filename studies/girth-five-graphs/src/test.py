"""Exercise separate verifier processes and each verifier's own graph routine."""
import ast
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile

MODES = (("-I", "-B"), ("-I", "-O", "-B"), ("-I", "-B", "-W", "error"))
FILES = ("src/intersect.py", "src/paths.py")


def altered(n, rows, length):
    edges = set(rows)
    graph = [set() for _ in range(n)]
    for i, j in edges:
        graph[i].add(j)
        graph[j].add(i)
    for u in range(n):
        for v in sorted(graph[u]):
            for w in sorted(graph[v] - {u}):
                for x in ([w] if length == 3 else sorted(graph[w] - {v})):
                    if x == u or x in graph[u] or (length == 4 and graph[x] & graph[u]):
                        continue
                    # Preserve order and size. Delete an unrelated edge.
                    drop = next(e for e in rows if set(e).isdisjoint((u, v, w, x)))
                    return sorted((edges - {drop}) | {tuple(sorted((u, x)))})
    raise RuntimeError("no suitable path")


def encode(n, rows):
    return b"%d %d\n" % (n, len(rows)) + b"".join(b"%d %d\n" % e for e in rows)


def check_routines():
    check_a = runpy.run_path(FILES[0])["graph"]
    check_b = runpy.run_path(FILES[1])["validate"]
    with Path("data/edges.txt").open() as src:
        tests = 0
        for line in src:
            n, count = map(int, line.split())
            edges = [tuple(map(int, next(src).split())) for _ in range(count)]
            check_a(n, edges)
            check_b(encode(n, edges), 0, n, count)
            for kind in (3, 4):
                damaged = altered(n, edges, kind)
                try:
                    check_a(n, damaged)
                except ValueError as exc:
                    if str(exc) != {3: "triangle", 4: "four-cycle"}[kind]:
                        raise
                else:
                    raise RuntimeError("set check missed a cycle")
                try:
                    check_b(encode(n, damaged), 0, n, count)
                except RuntimeError as exc:
                    if str(exc) != "repeated path endpoints":
                        raise
                else:
                    raise RuntimeError("path check missed a cycle")
                tests += 2
        if tests != 124:
            raise RuntimeError("wrong test count")
        print(tests, "planted cycles rejected")


def invoke(flags, path, *args):
    return subprocess.run((sys.executable, *flags, path, *args), capture_output=True,
                          env=dict(os.environ, CUDA_VISIBLE_DEVICES="", OMP_NUM_THREADS="2"))


def main():
    for file in Path("src").glob("*.py"):
        for node in ast.walk(ast.parse(file.read_bytes())):
            if isinstance(node, ast.Assert) or (
                isinstance(node, ast.Constant) and isinstance(node.value, (float, complex))
            ):
                raise RuntimeError("forbidden Python expression")
    for flags in MODES:
        subprocess.run((sys.executable, *flags, __file__, "cycles"), check=True)
    raw = Path("data/edges.txt").read_bytes()
    header, body = raw.split(b"\n", 1)
    n, m = map(int, header.split())
    rows = body.splitlines(keepends=True)
    pairs = [tuple(map(int, row.split())) for row in rows[:m]]
    tail = b"".join(rows[m:])
    cases = [raw[:-3], raw+b"x", b"", b"137 714\n"+body,
             raw.replace(rows[0], rows[1], 1), raw.replace(rows[0], b"0 0\n", 1),
             raw.replace(rows[0], b"0 137\n", 1), raw.replace(rows[0], b"00 1\n", 1)]
    for k in (3, 4):
        cases.append(encode(n, altered(n, pairs, k)) + tail)
    rejected = 0
    with tempfile.TemporaryDirectory(dir=".") as tmp:
        bad = Path(tmp) / "tampered.txt"
        for script in FILES:
            original = None
            for flags in MODES:
                ok = invoke(flags, script)
                if ok.returncode or ok.stderr or not ok.stdout:
                    raise RuntimeError(ok.stderr)
                if original is not None and ok.stdout != original:
                    raise RuntimeError("changed output")
                original = ok.stdout
                print(script, *flags, original.decode().strip(), flush=True)
                for data in cases:
                    bad.write_bytes(data)
                    run = invoke(flags, script, bad)
                    if run.returncode != 1 or run.stdout or not run.stderr or b"Traceback" in run.stderr:
                        raise RuntimeError("invalid rejection")
                    rejected += 1
    print(rejected, "damaged files rejected")


if __name__ == "__main__":
    if sys.argv[1:] == ["cycles"]:
        check_routines()
    else:
        main()
