"""Replay the full audit in the current mode, or compare all three isolated modes."""

import hashlib
import importlib.util
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
HERE = Path(__file__).resolve()


def integrity():
    expected = {
        p.relative_to(ROOT).as_posix()
        for pattern in ("*.py", "*.cpp", "*.md", "R4.txt", "results/*", "lean/*")
        for p in ROOT.glob(pattern)
        if p.is_file()
    }
    recorded = set()
    for line in (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        claimed, filename = line.split("  ", 1)
        if filename not in expected or filename in recorded or (ROOT / filename).is_symlink():
            raise ValueError("unexpected manifest path")
        if hashlib.sha256((ROOT / filename).read_bytes()).hexdigest() != claimed:
            raise ValueError("digest mismatch for " + filename)
        recorded.add(filename)
    if expected != recorded:
        raise ValueError("incomplete manifest")


def verifier():
    spec = importlib.util.spec_from_file_location("audit", ROOT / "verify_zeta_polys_exact.py")
    v = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(v)
    return v


def mutations(v):
    rejected = 0

    def trial(obj, path, value, test):
        nonlocal rejected
        target = obj
        for key in path[:-1]:
            target = target[key]
        key = path[-1]
        old = target[key]
        if old == value:
            raise ValueError("no change")
        try:
            target[key] = value
            test(obj)
        except ValueError:
            rejected += 1
        else:
            raise ValueError("accepted mutation at " + str(path))
        finally:
            target[key] = old

    for name in ("first", "landau", "directions", "comparisons"):
        rows = v.read(name)
        if name == "comparisons":
            rows = rows["mty"]
        for p in rows.values():
            a = p["coeff"]

            def test(row):
                v.polynomial(row, len(a) - 1, name == "first")

            trial(p, ["sos", 0, 0], -1, test)
            trial(p, ["sos", 0, 0], p["sos"][0][0] + 1, test)
            trial(p, ["sos", -1, 1, 0], p["sos"][-1][1][0] + 1, test)
            trial(p, ["coeff", 2], -1, test)
            trial(p, ["coeff", 2], a[2] + 1, test)
            trial(p, ["floors", "landau"], p["floors"]["landau"] - 1, test)
            trial(p, ["floors", "height"], p["floors"]["height"] + 1, test)
            if name == "first":
                trial(p, ["measure", 0, 1], -1, test)
                trial(p, ["measure", 0, 0], 10**48 + 1, test)
    for d in v.FLOORS:
        w = v.read("dual_" + str(d))

        def test_dual(row):
            v.dual(row, d)

        trial(w, ["segments", 1, 1, "atoms", 0, 1], -1, test_dual)
        trial(w, ["segments", 1, 1, "cap"], 1, test_dual)
        trial(w, ["segments", 0, 0], 2 * 10**11, test_dual)
        trial(w, ["bound"], "35", test_dual)
    comp = v.read("comparisons")
    dr = v.read("directions")
    best = v.read("landau")["156"]
    tab = v.read("tables")

    def test_apps(row):
        v.applications(row, dr, best, tab)

    for path in (
        ["kv", "new", "constant"],
        ["kv", "new", "angle"],
        ["dedekind", "height", 1],
        ["rankin", "8", 0],
        ["dirichlet", "2", 0],
    ):
        trial(comp, path, 1, test_apps)
    p = v.read("primes")
    prime = v.module("verify_primes")
    trial(p, ["limit"], 99999999, prime.verify)
    trial(p, ["bins", -1, "gap", 0], 47326691, prime.verify)
    m = v.read("majorants")
    maj = v.module("verify_majorants")
    trial(m, ["arcs", 0, "g", 0], m["arcs"][0]["g"][0] + 1, maj.verify)
    trial(m, ["poisson", 0, "cos", 1], m["poisson"][0]["cos"][1] + 1, maj.verify)
    trial(m, ["exponential", 0, "upper_gap"], m["exponential"][0]["upper_gap"] + 1, maj.verify)
    print("Semantic mutations rejected", rejected, "of", rejected)


def audit():
    v = verifier()
    v.verify()
    mutations(v)
    print("PASS")


def main():
    integrity()
    if sys.argv[1:] == ["--triple"]:
        modes = (["-I", "-B"], ["-I", "-O", "-B"], ["-I", "-B", "-W", "error"])
        children = [
            subprocess.Popen([sys.executable, *flags, str(HERE)], cwd=ROOT, stdout=subprocess.PIPE)
            for flags in modes
        ]
        outputs = [proc.communicate()[0] for proc in children]
        if any(proc.returncode for proc in children) or len(set(outputs)) != 1:
            raise ValueError("parity failure")
        if outputs[0] != (ROOT / "R4.txt").read_bytes():
            raise ValueError("transcript mismatch")
        sys.stdout.buffer.write(outputs[0])
    elif len(sys.argv) == 1:
        audit()
    else:
        raise ValueError("unexpected arguments")


if __name__ == "__main__":
    main()
