"""Exercise both file readers and perturb the mathematical inputs separately."""
from hashlib import sha256
import json
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT/"python"/"verify_circulant_bh.py"
V = runpy.run_path(str(SCRIPT))


def require(ok, detail):
    if not ok:
        raise RuntimeError(detail)


def entries(obj):
    for key, value in (obj.items() if isinstance(obj, dict) else enumerate(obj)):
        if type(value) is int:
            yield obj, key
        else:
            yield from entries(value)


def file_tests(work, binary):
    script = work/"python"/SCRIPT.name
    script.parent.mkdir()
    shutil.copyfile(SCRIPT, script)
    commands = ([sys.executable, "-I", "-B", str(script)], [str(binary)])
    original = (ROOT/"certificate.json").read_bytes()
    data = json.loads(original)
    require(V["encode"](data) == original, "noncanonical original")

    def trial(raw, valid=False, corrupt_hash=False):
        (work/"certificate.json").write_bytes(raw)
        digest = sha256(raw).hexdigest() if not corrupt_hash else "0"*64
        (work/"certificate.sha256").write_text(digest+"  certificate.json\n", encoding="ascii")
        for command in commands:
            r = subprocess.run(command, cwd=work, capture_output=True)
            if valid:
                require(r.returncode == 0, (command, r.stderr))
            else:
                require(r.returncode == 1 and b"certificate mismatch" in r.stderr,
                        (command, r.returncode, r.stderr, digest))

    trial(original, valid=True)
    trial(original, corrupt_hash=True)
    changes = set()
    for section in data.values():
        cells = list(entries(section))
        # Sample across the whole section, including its first and last fields.
        size = min(12, len(cells))
        for i in range(size):
            parent, key = cells[i*(len(cells)-1)//(size-1)]
            parent[key] += 1
            raw = V["encode"](data)
            parent[key] -= 1
            require(raw != original and raw not in changes, "duplicate edit")
            trial(raw)
            changes.add(raw)
    require(len(changes) >= 60, "too few rehashed forgeries")
    return len(changes)


def algebra_tests():
    killed = set()

    def kill(key, detected):
        require(key not in killed and detected, ("surviving or duplicate perturbation", key))
        killed.add(key)

    for j in range(4):
        mask = 1 ^ (1 << j)
        kill(("sign", mask), any(V["real_corr"](mask, 4, d) for d in range(1, 4)))
    for w in V["WORDS"][1:]:
        require(V["perfect4"](w), "bad control word")
        for j in range(len(w)):
            bad = w[:j]+((w[j]+1) % 4,)+w[j+1:]
            kill(("phase", bad), not V["perfect4"](bad))
    for p in V["PRIMES"]:
        w = [j*j % p for j in range(p)]
        require(V["phase_corr"](w, 1) == [1]*p, "bad control shift")
        bad = w.copy()
        bad[0] += 1
        off = any(V["phase_corr"](bad, d) != [1]*p for d in range(1, p))
        nonflat = any(V["dft_norm"](bad, k) != [p]+[0]*(p-2) for k in range(p))
        kill(("quadratic", p), off and nonflat)
        # Replace the cyclic shift by a shift with one repeated endpoint.
        indices = [(j+1) % p for j in range(p)]
        indices[0] = indices[-1]
        v = [0]*p
        for j, t in enumerate(indices):
            v[(w[j]-w[t]) % p] += 1
        kill(("index", p), any(x != v[-1] for x in v[:-1]))
    for r in range(6):
        for upper in (False, True):
            c = [1]*36
            for offset in ((24, 30) if upper else (12, 18)):
                c[r+offset] = -1
            reduced = V["reduce36"](c)
            index = r + 6*int(upper)
            require(reduced[index] == 4, "bad ceiling witness")
            reduced[index] += 2
            kill(("coefficient", index), max(map(abs, reduced)) > 4)
    require(len(killed) >= 40, "too few algebraic perturbations")
    return len(killed)


def main():
    binary = Path(sys.argv[1]).resolve(strict=True)
    algebra = algebra_tests()
    with TemporaryDirectory() as temp:
        files = file_tests(Path(temp), binary)
    print(f"Mutations killed 100% ({files} rehashed files in both readers, "
          f"{algebra} algebraic, 1 checksum)")


if __name__ == "__main__":
    main()

