"""Rebuild the Lean declarations from the published binary rows."""
from itertools import combinations
from math import comb
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
TARGET = ROOT.joinpath("lean", "Records.lean")
MARKER = "-- Computed tables follow.\n"
PUBLIC = {57: 2905, 60: 3146}


def packed(name, entries, width, block):
    """Store several fixed-width fields in each hexadecimal numeral."""
    if max(entries) >= 2 ** width:
        raise ValueError(name)

    def tree(lo, hi, depth):
        pad = " " * depth
        if hi - lo == 1:
            fields = entries[lo*block:hi*block]
            return pad + hex(sum(x << (j*width) for j, x in enumerate(fields)))
        mid = (lo+hi)//2
        return (pad + f"(cond (Nat.ble {mid*block} i)\n"
                + tree(mid, hi, depth+2) + "\n" + tree(lo, mid, depth+2) + ")")

    body = tree(0, (len(entries)+block-1)//block, 4)
    return (f"def {name} (i : Nat) : Nat :=\n  let packed : Nat :=\n{body}\n"
            f"  (packed >>> ((i % {block}) * {width})) % {1 << width}\n")


def declarations(n, old):
    lines = ROOT.joinpath("data", f"code{n}.txt").read_text(encoding="ascii").splitlines()
    if any(len(s) != n or set(s) - set("01") or s.count("1") != 8 for s in lines):
        raise ValueError("invalid row")
    rows = [int(s, 2) for s in lines]
    m = len(rows)
    if m != {57: 2916, 60: 3149}[n] or m <= old:
        raise ValueError("no improvement")
    owners = [None] * comb(n, 4)
    for i, x in enumerate(rows):
        for subset in combinations([a for a in range(n) if x >> a & 1], 4):
            r = sum(comb(a, j) for j, a in enumerate(subset, 1))
            if owners[r] is not None:
                raise ValueError((n, i, r))
            owners[r] = i
    a, b = next((a, b) for a, b in combinations(range(m), 2)
                if (rows[a] ^ rows[b]).bit_count() == 10)
    yield f"namespace N{n}\n"
    yield packed("rows", rows, n, 128)
    yield packed("tag", [x or 0 for x in owners], m.bit_length(), 1024)
    yield f"def code : Fin {m} → Word {n} := fun i => word {n} (rows i.val)\n"
    proofs = []

    def join(start, size):
        name = f"check_{start}_{size}"
        if size <= 96:
            value = "by decide +kernel"
        else:
            length = size//2
            left = join(start, length)
            right = join(start+length, size-length)
            value = (f"\n  runJoin (p := rowOK {n} rows tag) {start} {length} "
                     f"{size-length} {left} {right}")
        proofs.append(f"private theorem {name} : run (rowOK {n} rows tag) "
                      f"{start} {size} = true :={(' ' if size <= 96 else '')}{value}\n")
        return name

    result = join(0, m)
    yield from proofs
    yield (f"theorem certified : Witness {n} {m} code :=\n"
           f"  sound {n} {m} rows tag {result} ⟨{a}, by decide⟩ ⟨{b}, by decide⟩\n"
           "    (by decide) (by decide +kernel)\n")
    yield f"end N{n}\n"
    yield (f"theorem A{n}_10_8 : {old} < {m} ∧ LowerBound {n} 10 8 {m} :=\n"
           f"  ⟨by decide, lower N{n}.certified⟩\n\n#print axioms N{n}.certified\n#print axioms A{n}_10_8\n")


def main():
    before = TARGET.read_text(encoding="utf-8")
    core = before.partition(MARKER)[0]
    text = core + MARKER + """
namespace Records
open Packing
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

"""
    for n, old in PUBLIC.items():
        text += "\n".join(declarations(n, old)) + "\n"
    text += "end Records\n"
    if sys.argv[1:] == ["--write"]:
        TARGET.write_text(text, encoding="utf-8")
    elif sys.argv[1:] or text != before:
        raise SystemExit("expected matching declarations, or --write to regenerate")
    print("Lean data and checks match the binary files")


if __name__ == "__main__":
    main()
