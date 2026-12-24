"""Plant one mistake at a time and confirm that it is rejected.

    python3 -I -B oracle/faults.py python
    python3 -I -B oracle/faults.py lean

Each entry replaces one piece of text, which must occur exactly once. The changed copy lives in a
temporary folder. A Python fault counts as caught only if the replay ends with FAIL on the named check.
A Lean fault counts as caught only if the build or the axiom audit reports an error in the named file.
The unchanged copy is run first and must pass.
"""

from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import queue
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent.parent
WORKERS = 4

PYTHON = [
    ("plus sign in the covariance update", "v[i] * v[j] / g for j", "-v[i] * v[j] / g for j", "separate updates equal"),
    ("noise left out of the gain", "prod *= (quad(p, a) + s)", "prod *= (quad(p, a) + 0)", "product of 1 + S"),
    ("wrong cumulative gain", "Q(2648306, 8281)", "Q(2648305, 8281)", "product of 1 + S"),
    ("probe without whitening", "return [h + m * m, -rho * m * m]", "return [h + m * m, rho * m * m]", "whitened probe, closed form"),
    ("wrong gain over the loading direction", "Q(2002), Q(400050001", "Q(2001), Q(400050001", "exact gains"),
    ("target covariance not transformed", "mul(mul(t, yy), tr(t))", "mul(mul(t, yy), t)", "invertible change of target"),
    ("matrix that is not orthogonal", "[Q(2, 3), Q(-2, 3), Q(1, 3)]]", "[Q(2, 3), Q(-2, 3), Q(2, 3)]]", "orthogonal change of the sensors"),
    ("loss linear in the error", "m**4 * (h - s) ** 2 /", "m**4 * (h - s) /", "loss from a wrong noise level"),
    ("limit without the factor two", "< Q(1, 2)", "< Q(1, 4)", "less than half is lost"),
    ("interval end too large", "== (Q(0), Q(24, 25))", "== (Q(0), Q(1))", "first interval"),
    ("wrong value with the anchor", "== Q(482, 145)", "== Q(483, 145)", "second setting"),
    ("five times instead of six", "vals[1] == 6 * vals[0]", "vals[1] == 5 * vals[0]", "third setting"),
    ("wrong anchor correlation", "z1, z2 = Q(3, 5), Q(-3, 5)", "z1, z2 = Q(3, 5), Q(3, 5)", "second interval"),
    ("composition in the wrong order", "tuple(g[x] for x in h)", "tuple(h[x] for x in g)", "four dimensional action, all products"),
    ("wrong Gram matrix", "tuple(2 if i == j else 1", "tuple(1 if i == j else 0", "it preserves I + J"),
    ("sign left out", "tuple(parity(g) * int(g[j] == i)", "tuple(int(g[j] == i)", "is by rotations"),
    ("basis vectors not orthonormal", "- Q(1, 4), Q(-1, 20)", "- Q(1, 5), Q(-1, 20)", "over Q(sqrt 5)"),
    ("wrong exterior square", "(c * c - chi[k]) // 2 for", "(c * c + chi[k]) // 2 for", "character table"),
    ("determinant condition dropped", "ok and (kills or d == -1)", "ok and kills", "representations of dimension 4"),
]

LEAN = [
    ("covariance update with a plus sign", "SchurEig/ChainRule.lean", "  S - scale (quad S a + s)⁻¹ (outer (S.app a) (S.app a))", "  S + scale (quad S a + s)⁻¹ (outer (S.app a) (S.app a))"),
    ("permanent instead of determinant", "ExactMatrix/Det.lean", "if j % 2 = 0 then 1 else -1", "if j % 2 = 0 then 1 else 1"),
    ("wrong cumulative gain", "SchurEig/Witness.lean", "theorem gains_value : gains model.XX (model.cond inverse) probes noise = 2648306 / 8281", "theorem gains_value : gains model.XX (model.cond inverse) probes noise = 2648305 / 8281"),
    ("best score without the disturbance", "SchurEig/Nuisance.lean", "      (s + M * M) / (s * (s + M * M * (1 + ρ * ρ))) := by\n  have h1", "      (s + M * M) / (s * (s + M * M * (1 + ρ))) := by\n  have h1"),
    ("wrong exact gain", "SchurEig/Nuisance.lean", "(loading 1) = 2002", "(loading 1) = 2001"),
    ("wrong score after reversal", "SchurEig/Nuisance.lean", "condU (1/10) (vec2 0 1) = 1000", "condU (1/10) (vec2 0 1) = 0"),
    ("stretching called harmless", "SchurEig/Invariance.lean", "(Nuisance.best 1 10 (1/10))) ≠", "(Nuisance.best 1 10 (1/10))) ="),
    ("loss linear in the error", "SchurEig/NoiseMismatch.lean", "((h - s) * (h - s)) / ((s + M * M) * lossDen ρ M s h) := by", "(h - s) / ((s + M * M) * lossDen ρ M s h) := by"),
    ("wrong exact loss", "SchurEig/NoiseMismatch.lean", "27000000 / 55152069427", "27000001 / 55152069427"),
    ("interval up to one", "SchurEig/Minimax.lean", "PSD (model (4/5) (3/5) c).full ↔ 0 ≤ c ∧ c ≤ 24/25", "PSD (model (4/5) (3/5) c).full ↔ 0 ≤ c ∧ c ≤ 1"),
    ("value with the anchor too small", "SchurEig/Minimax.lean", "(vec2 83 50) (482/145) := by", "(vec2 83 50) (481/145) := by"),
    ("five times instead of six", "SchurEig/Minimax.lean", "w = 6 * v", "w = 5 * v"),
    ("opposite orientation in the key lemma", "S5Chirality/Frobenius.lean", "(hne : C ≠ 1) : det F = -1", "(hne : C ≠ 1) : det F = 1"),
    ("dihedral relation in the key lemma", "S5Chirality/Frobenius.lean", "(hFC : F * C = C * (C * F))", "(hFC : F * C = C * (C * (C * (C * F))))"),
    ("obstruction claimed for odd permutations", "S5Chirality/Obstruction.lean", "(hdet : ∀ g, det (φ g) = 1) :\n    ∀ g, Even g → φ g = 1 := by", "(hdet : ∀ g, det (φ g) = 1) :\n    ∀ g, ¬ Even g → φ g = 1 := by"),
    ("orientation of the five dimensional action", "S5Chirality/Embeddings.lean", "signedRep K g = 1 ∧ det (signedRep K g) = 1", "signedRep K g = 1 ∧ det (signedRep K g) = -1"),
    ("wrong Gram matrix", "S5Chirality/Embeddings.lean", "intB K = fun i j => if i = j then 2 else 1", "intB K = fun i j => if i = j then 1 else 0"),
    ("square root of six", "S5Chirality/Embeddings.lean", "theorem orthoFrame {s : K} (hs : s * s = 5)", "theorem orthoFrame {s : K} (hs : s * s = 6)"),
    ("planted sorry", "S5Chirality/GoldenField.lean", "theorem root5_sq : root5 * root5 = 5 := by apply ext <;> decide +kernel", "theorem root5_sq : root5 * root5 = 5 := by sorry"),
    ("planted axiom", "S5Chirality/GoldenField.lean", "theorem root5_sq : root5 * root5 = 5 := by apply ext <;> decide +kernel", "axiom planted : root5 * root5 = 5\ntheorem root5_sq : root5 * root5 = 5 := planted"),
    ("compiled evaluation", "SchurEig/Witness.lean", "noise = 2648306 / 8281 := by\n  decide +kernel", "noise = 2648306 / 8281 := by\n  native_decide"),
]


def replace(path, old, new):
    text = path.read_text(encoding="utf-8")
    if text.count(old) != 1:
        raise SystemExit(f"text to replace occurs {text.count(old)} times in {path.name}: {old!r}")
    path.write_text(text.replace(old, new), encoding="utf-8")


def run(command, folder):
    done = subprocess.run(command, cwd=folder, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, text=True, encoding="utf-8", check=False)
    return done.returncode, done.stdout


def python_faults(box):
    script = box / "verify.py"
    source = ROOT / "oracle" / "verify.py"
    command = [sys.executable, "-I", "-B", str(script)]
    shutil.copy(source, script)
    if run(command, box)[0] != 0:
        raise SystemExit("the unchanged replay fails")
    caught = 0
    for name, old, new, expected in PYTHON:
        shutil.copy(source, script)
        replace(script, old, new)
        code, out = run(command, box)
        hit = [line for line in out.splitlines() if line.startswith("FAIL") and expected in line]
        ok = code == 1 and bool(hit) and "Traceback" not in out
        caught += ok
        print(f"{'caught' if ok else 'MISSED'}: {name}")
    return caught, len(PYTHON)


def lean_verdict(copy):
    code, out = run(["lake", "build", "--wfail"], copy)
    if code == 0:
        code, out = run(["lake", "env", "lean", "Audit.lean"], copy)
    return code, out


def lean_faults(box):
    first = box / "copy0"
    shutil.copytree(ROOT, first)
    code, out = lean_verdict(first)
    if code != 0:
        raise SystemExit("the unchanged package fails\n" + out)
    free = queue.Queue()
    free.put(first)
    for i in range(1, WORKERS):
        free.put(Path(shutil.copytree(first, box / f"copy{i}")))

    def plant(entry):
        _, file, old, new = entry
        copy = free.get()
        try:
            path = copy / file
            original = path.read_text(encoding="utf-8")
            replace(path, old, new)
            code, out = lean_verdict(copy)
            path.write_text(original, encoding="utf-8")
        finally:
            free.put(copy)
        return code != 0 and (f"error: {file}:" in out or "Audit.lean" in out), out

    caught = 0
    with ThreadPoolExecutor(WORKERS) as pool:
        for entry, (ok, out) in zip(LEAN, pool.map(plant, LEAN)):
            caught += ok
            print(f"{'caught' if ok else 'MISSED'}: {entry[0]}", flush=True)
            if not ok:
                print(out)
    return caught, len(LEAN)


def main():
    modes = {"python": python_faults, "lean": lean_faults}
    if len(sys.argv) != 2 or sys.argv[1] not in modes:
        raise SystemExit("usage: faults.py python|lean")
    with tempfile.TemporaryDirectory() as folder:
        caught, planted = modes[sys.argv[1]](Path(folder))
    print(f"{caught} of {planted} planted mistakes caught")
    return 0 if caught == planted else 1


if __name__ == "__main__":
    sys.exit(main())
