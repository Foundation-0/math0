"""Test internal faults and guard deletions on the paired implementations."""
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

sys.path[:0] = [str(Path(__file__).resolve().parents[1]), str(Path(__file__).resolve().parent)]

from harness import ROOT, compilers, configure, interpreters, run, same
from mutations import instrument, trials


def main():
    configure()
    cases = tuple(trials())
    keys = [name for name, _, _ in cases]
    faults = sum(ok for _, _, ok in cases)
    if len(set(keys)) != len(cases) or faults != 222 or len(cases) != 230:
        raise RuntimeError("mutation inventory drift")
    plain = "".join(s+"\n" for _, s, _ in cases).encode()
    disabled = "".join("off "+s+"\n" for _, s, _ in cases).encode()
    enabled = "".join(key+" "+s+"\n" for key, s, _ in cases).encode()
    trace = "".join(key+"\n" for key in keys).encode()
    baseline = b"".join(b"OK\n" if good else b"NO\n" for _, _, good in cases)
    target = b"".join(b"NO\n" if good else b"OK\n" for _, _, good in cases)
    with TemporaryDirectory() as path:
        out = Path(path)
        instrument(ROOT, out)
        original = [*interpreters(ROOT / "verify.py"), [ROOT / "build/release"], [ROOT / "build/san"]]
        mutated = [*interpreters(out / "inject.py"), *compilers(out, out)]
        for original_cmd, cmd in zip(original, mutated, strict=True):
            same(run(original_cmd, data=plain, status=1), baseline, "unmodified verifier")
            same(run(cmd, data=disabled, status=1), baseline, "dormant mutations")
            actual = run(cmd, data=enabled, status=1, diagnostics=trace)
            same(actual, target, "surviving internal mutant")
    print(f"Internal faults killed {faults}/{faults}. Guard deletions killed 8/8. All five modes.")


if __name__ == "__main__":
    main()
