"""Black-box tests of the C parser and the connection between I and S records."""

from pathlib import Path
import subprocess

PROGRAM = Path(__file__).resolve().parents[1] / "build/native"
GOOD = ["I 1 1 1", "S 1 1 1 2 1 2", "R 1 1 2 1 2", "F 1 1 2 1 1 2"]


def run(text, valid):
    p = subprocess.run([PROGRAM], input=text, text=True, capture_output=True, timeout=10)
    if valid:
        if p.returncode or p.stderr or "differing_bits=0" not in p.stdout:
            raise ValueError("valid stream failed", p.stderr)
    elif p.returncode != 1 or "native:" not in p.stderr:
        raise ValueError("corrupt stream accepted or verifier crashed", text, p.stderr)


def stream(records):
    return f"{len(records)}\n" + "\n".join(records) + "\n"


def main():
    good = stream(GOOD)
    run(good, True)
    broken = ["", "-1", "65537", "1 I 0", "1 I 33", "1 X 1", "1 I 1 1",
              "1 I 1 1x 1", "1 I 1 9223372036854775808 0", "1 I 1 -9223372036854775809 0",
              good + "0", stream(GOOD[:-1])]
    for old, new in [(0, "I 1 1 0"), (1, "S 1 1 2 1 1 2"), (1, "S 1 1 1 1 2 2"),
                     (1, "S 1 1 1 2 1 3"), (2, "R 1 1 2 1 3"), (3, "F 1 1 3 1 1 2"),
                     (3, "F 1 1 2 2 1 2"), (3, "F 1 1 2 1 1 0")]:
        records = GOOD.copy()
        records[old] = new
        broken.append(stream(records))
    for text in broken:
        run(text, False)
    print(f"native stream corruptions rejected={len(broken)}")


if __name__ == "__main__":
    main()
