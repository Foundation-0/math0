"""Render certificate data as declarations for replay in the kernel."""

from pathlib import Path
import sys


def name(q, n, d, w):
    return f"A_{n}_{d}_{w}" if w else f"Q{q}_{n}_{d}"


def emit(path):
    print("import Records.Linked\n\nnamespace Bounds\n")
    print("set_option maxRecDepth 8192\nset_option maxHeartbeats 5000000\n")
    for line in path.read_text().splitlines():
        a = line.split()
        q, n, d, w, old, b = map(int, a[:6])
        title = name(q, n, d, w)
        print(f"theorem {title} : Bound {q} {n} {d} {w} {b} :=")
        if a[6] == "S":
            s = int(a[7])
            src = name(q, n - 1, d, w - s)
            if w:
                print(
                    f"  shortenCW (w := {w}) (s := {s}) (by decide) (by decide) (by decide) {src}"
                )
            else:
                print(f"  shorten {src}")
        elif a[6] == "N":
            k, A, B, u, v, z, c, limit = a[7:15]
            terms = ", ".join(f"({i}, {x})" for i, x in zip(a[15::2], a[16::2]))
            print(f"  certifyLinked {n} {d} {w} {b} ⟨{A}, {B}, {u}, {v}, {z}⟩")
            print(f"    ⟨{k}, 0, {c}, [{terms}], {limit}⟩ (by decide +kernel)")
        else:
            r, t, c, limit = a[7:11]
            terms = ", ".join(f"({k}, {z})" for k, z in zip(a[11::2], a[12::2]))
            print(f"  certify {q} {n} {d} {w} {b}")
            print(f"    ⟨{r}, {t}, {c}, [{terms}], {limit}⟩ (by decide +kernel)")
        print(f"#print axioms {title}\n")
    print("end Bounds")


if __name__ == "__main__":
    emit(Path(sys.argv[1]))
