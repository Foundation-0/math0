"""Must-fail file mutations for both independent certificate readers."""

from pathlib import Path
import runpy


def main():
    root = Path(__file__).parent
    readers = (runpy.run_path(str(root.joinpath("oracle_a.py")))["check"],
               runpy.run_path(str(root.joinpath("oracle_b.py")))["inspect"])
    original = root.joinpath("n11.cert").read_bytes()
    row, rest = original.split(b"\n", 1)
    changes = {
        "empty": b"", "blank": b"\n", "no final LF": original[:-1],
        "duplicate": original + row + b"\n", "omitted cone": rest,
        "wrong order file": root.joinpath("n13.cert").read_bytes(),
        "missing kind": row.replace(b" C ", b" ") + b"\n" + rest,
        "CRLF": original.replace(b"\n", b"\r\n"), "extra LF": original+b"\n",
    }
    extra = {
        "bad order": "13 C 28 00011122233", "order sign": "+11 C 28 00011122233",
        "bad kind": "11 S 28 00011122233", "missing support": "11 C 00011122233",
        "support sign": "11 C +28 00011122233", "support padding": "11 C 028 00011122233",
        "support too large": "11 C 32 00011122233", "negative support": "11 C -1 00011122233",
        "missing palette": "11 C 28 ", "short palette": "11 C 28 0001112223",
        "long palette": "11 C 28 000111222330", "seventh colour": "11 C 28 60011122233",
        "bad digit": "11 C 28 0001112223X", "wrong maximal support": "11 C 12 00011122233",
        "monochromatic edge": "11 C 29 00011122233", "constant palette": "11 C 28 00000000000",
        "noncanonical vertex": "11 W 31 01,2,3,4", "reused vertex": "11 W 31 1,2,2,4",
        "out of order": "11 W 31 1,3,2,4", "fixed point": "11 W 31 0,1,2,3",
        "out of range": "11 W 31 1,2,3,11", "reflected collision": "11 W 31 1,2,3,10",
        "empty graph witness": "11 W 0 1,2,3,4", "triangle": "11 W 31 1,2,3",
        "path": "11 W 1 1,2,3,4,5", "missing clique edge": "11 W 3 1,2,3,4",
        "decimal support": "11 W 3.0 1,2,3,4", "junk after proof": "11 W 31 1,2,3,4 #",
        "non-ASCII digit": "11 C \u0662\u0668 00011122233",
    }
    changes.update({label: original + (text+"\n").encode() for label, text in extra.items()})
    for reader in readers:
        if reader(11, original) != 21:
            raise RuntimeError("positive fixture failed")
        if reader(11, original + b"11 W 7 1,2,3,4\n") != 21:
            raise RuntimeError("valid disjoint reflected cliques rejected")
        for name, payload in changes.items():
            try:
                reader(11, payload)
            except ValueError:
                continue
            raise RuntimeError("accepted invalid certificate: " + name)
    print(f"{len(changes)}/{len(changes)} distinct corruptions rejected by both readers")


if __name__ == "__main__":
    main()
