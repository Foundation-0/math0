"""Export exact natural-number inputs from oracle B, authenticated by early.txt."""
from pathlib import Path
import hashlib
import runpy
import sys


def table():
    here = Path(__file__).resolve().parent
    b = runpy.run_path(str(here / "early_b.py"))
    weighted, direct = b["normal_charges"](), b["propagate"]()
    reference = (here / "early.txt").read_text().splitlines()
    if len(reference) != 53:
        raise ValueError("coverage")
    yield "def inputs : Nat → Nat × Nat"
    for a, line in enumerate(reference, 11):
        scale = 32 if a == 15 else 12
        x = weighted[a] + scale * direct[a]
        y = scale * sum(b["endpoint_share"](a + 2, d) for d in range(1, a + 3))
        h = hashlib.sha256((hex(x) + hex(y)).encode("utf-8")).hexdigest()
        if line != f"{a} {(x * 10**9 + y - 1)//y} {h}":
            raise ValueError(f"early.txt mismatch at {a}")
        yield f"  | {a} => ({hex(x)}, {hex(y)})"
    yield "  | _ => (1, 0)"


if __name__ == "__main__":
    source_file = Path(__file__).resolve().parent / "lean" / "Early.lean"
    start, rest = source_file.read_text().split("-- BEGIN TERNARY INPUTS\n")
    _, end = rest.split("-- END TERNARY INPUTS\n")
    expected = start + "-- BEGIN TERNARY INPUTS\n" + "\n".join(table()) + "\n-- END TERNARY INPUTS\n" + end
    if sys.argv[1:] == ["--write"]:
        source_file.write_text(expected)
    elif source_file.read_text() != expected:
        raise ValueError("numerical input table in Early.lean")
    print("Early.lean inputs verified against oracle B and early.txt for 11 through 63")
