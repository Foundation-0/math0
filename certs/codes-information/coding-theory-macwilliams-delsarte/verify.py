"""Rebuild deterministic artifacts, then verify them with separate oracles."""
import argparse
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import sys

# Isolated mode omits the script directory. Load siblings relative to this file.
ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
import classical
import codes
import delsarte
import drift
import fixtures
import krawtchouk as kraw
import nonlinear


def _encode(rows):
    return b"".join((json.dumps(row, sort_keys=True, separators=(",", ":"),
                                allow_nan=False) + "\n").encode("ascii") for row in rows)


def _manifest(artifacts):
    return "".join(f"{sha256(blob).hexdigest()}  {name}\n"
                   for name, blob in sorted(artifacts.items())).encode("ascii")


def generate():
    table = kraw.binomial
    code_rows = codes.build(table)
    lp_rows = delsarte.build(table)
    comparisons = classical.build(lp_rows, table)
    artifacts = {
        "data/codes.jsonl": _encode(code_rows),
        "data/nonlinear.jsonl": _encode(nonlinear.build()),
        "data/delsarte.jsonl": _encode(lp_rows),
        "data/classical.jsonl": _encode(comparisons),
        "data/krawtchouk.jsonl": _encode(kraw.build()),
        "data/drift.jsonl": _encode(drift.build(table)),
        "native/fixtures.h": fixtures.render(code_rows, lp_rows + comparisons, table),
    }
    artifacts["SHA256SUMS"] = _manifest(artifacts)
    return artifacts


def check_artifacts(observed, generated):
    if observed.keys() != generated.keys():
        raise ValueError("artifact set mismatch")
    files = {name: blob for name, blob in observed.items() if name != "SHA256SUMS"}
    if observed["SHA256SUMS"] != _manifest(files):
        raise ValueError("digest mismatch")
    for name, expected in generated.items():
        if observed[name] != expected:
            raise ValueError(f"regeneration mismatch in {name}")


def corrupt_artifacts(generated):
    count = 0
    for name in generated:
        damaged = generated.copy()
        damaged[name] = damaged[name][:-1]
        for rehash in (False, True):
            if rehash:
                if name == "SHA256SUMS":
                    continue
                damaged["SHA256SUMS"] = _manifest(
                    {key: blob for key, blob in damaged.items() if key != "SHA256SUMS"})
            try:
                check_artifacts(damaged, generated)
            except ValueError:
                count += 1
            else:
                raise ValueError("undetected artifact corruption")
    return count


def check_attainment(code_rows, lp_rows):
    by_target = {(r["q"], r["n"], r["d"]): r for r in lp_rows}
    for code in code_rows:
        target = code["q"], code["n"], code["d"]
        optimum = by_target[target]
        if (Fraction(optimum["bound"]) != sum(code["A"])
                or optimum["primal"] != list(map(str, code["A"]))):
            raise ValueError("attaining code differs from LP certificate")
    for target, bound in [((2, 10, 5), 12), ((2, 16, 6), 256), ((3, 11, 6), 243),
                          ((2, 7, 3), 16), ((2, 24, 8), 4096)]:
        if by_target[target]["bound"] != str(bound):
            raise ValueError("incorrect exclusion threshold")


def verify(artifacts):
    def read(stem):
        return [json.loads(line) for line in artifacts[f"data/{stem}.jsonl"].splitlines()]

    matrix = kraw.recurrence
    tables, code_rows, lp = read("krawtchouk"), read("codes"), read("delsarte")
    families, errors = read("classical"), read("drift")
    kraw.verify(tables)
    codes.verify(code_rows, matrix)
    delsarte.verify(lp, matrix)
    check_attainment(code_rows, lp)
    examples = read("nonlinear")
    nonlinear.verify(examples, lp)
    classical.verify(families, lp, matrix)
    drift.verify(errors, matrix)
    counts = dict(artifacts=corrupt_artifacts(artifacts), codes=codes.mutations(code_rows, matrix),
                  nonlinear=nonlinear.mutations(examples, lp), tables=kraw.mutations(), lp=delsarte.mutations(lp, matrix),
                  classical=classical.mutations(families, matrix), drift=drift.mutations(errors, matrix))
    print(f"codes={len(code_rows)} self_dual={sum(c['self_dual'] for c in code_rows)} "
          f"words_per_traversal={sum(sum(c['A'])+sum(c['B']) for c in code_rows)} "
          f"macwilliams={2*sum(c['n']+1 for c in code_rows)} residual=0")
    print(f"tables={len(tables)} entries={sum((r['n']+1)**2 for r in tables)} "
          f"orthogonality=0 involution=0 symmetry=0 binary64_failures={len(errors)}")
    print(f"lp_optima={len(lp)} gap=0 attained={len(code_rows)+len(examples)} comparisons={len(families)}")
    print("mutations " + " ".join(f"{k}={v}" for k, v in counts.items()))
    print(f"PASS rejected={sum(counts.values())}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="replace the generated data and header")
    args = parser.parse_args()
    generated = generate()
    if args.write:
        verify(generated)
        (ROOT / "data").mkdir(exist_ok=True)
        for name, blob in generated.items():
            (ROOT / name).write_bytes(blob)
    actual = {str(path.relative_to(ROOT)): path.read_bytes()
              for path in (ROOT / "data").glob("*.jsonl")}
    for name in ("native/fixtures.h", "SHA256SUMS"):
        actual[name] = (ROOT / name).read_bytes()
    check_artifacts(actual, generated)
    if not args.write:
        verify(actual)


if __name__ == "__main__":
    main()
