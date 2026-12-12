"""Three empty-directory reconstructions, then one corruption per proof row."""

from collections import Counter
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from elliptic.models import require


BUILDS = ROOT / "build"
REFERENCE = (ROOT / "certificates/elliptic.cert").read_bytes()
FLAGS = (("-I", "-B"), ("-I", "-O", "-B"), ("-I", "-B", "-W", "error"))


def corruptions():
    lines = REFERENCE.splitlines(keepends=True)
    counts = Counter(line.split()[0].decode("ascii") for line in lines)
    require(counts == {"model": 8, "cm": 13, "finite": 350, "tate": 50, "class": 3,
                       "height": 10, "lutz": 6, "small": 16, "basis": 3, "quartic": 46,
                       "descent": 6, "triangle": 3}, "record counts")
    offset = 0
    for i, line in enumerate(lines):
        fields = line.split()
        numeric = [j for j, f in enumerate(fields) if f.lstrip(b"-").isdigit()]
        index = numeric[i % len(numeric)]
        fields[index] = str(int(fields[index])+1).encode("ascii")
        yield REFERENCE[:offset] + b" ".join(fields) + b"\n" + REFERENCE[offset+len(line):]
        offset += len(line)
    yield b""
    yield REFERENCE[1:]
    yield REFERENCE[:-1]
    yield REFERENCE + b"\x00"
    yield REFERENCE + b"\n"
    yield REFERENCE + lines[0]
    yield REFERENCE.replace(b" ", b"  ", 1)
    yield REFERENCE.replace(b"\n", b"\r\n")
    yield lines[1] + lines[0] + b"".join(lines[2:])
    yield REFERENCE[:255] + b"\xff" + REFERENCE[256:]
    yield b"0"*65537
    yield REFERENCE.replace(b"11a1", b"11a2")


def execute(cmd, directory, expected, status=0):
    proc = subprocess.run(cmd, cwd=directory, capture_output=True, timeout=60)
    require(proc.returncode == status and not proc.stderr and proc.stdout == expected,
            f"{cmd[0]} exit {proc.returncode} stderr {proc.stderr!r}, output bytes {len(proc.stdout)}")


def test():
    with TemporaryDirectory(dir=BUILDS) as tmp:
        temp = Path(tmp)
        bad = list(corruptions())
        require(len(set(bad)) == len(bad) and REFERENCE not in bad, "duplicate mutation")
        paths = [temp/"valid"]
        paths[0].write_bytes(REFERENCE)
        for i, content in enumerate(bad):
            path = temp/f"fault-{i}"
            path.write_bytes(content)
            paths.append(path)
        verdicts = b"verified\n" + b"rejected\n"*len(bad)
        for i, flags in enumerate(FLAGS):
            home = temp/f"isolated-{i}"
            home.mkdir()
            shutil.copy(ROOT/"run.py", home)
            shutil.copytree(ROOT/"elliptic", home/"elliptic")
            python = [sys.executable, *flags, "run.py"]
            launch = [python, [BUILDS/"verify"], [BUILDS/"verify-san"]]
            for cmd in launch:
                execute(cmd, home, REFERENCE)
                execute([*cmd, *paths], home, verdicts, 1)
                execute([*cmd, paths[0]], home, b"verified\n")
            require(not list(home.rglob("*.pyc")), "bytecode cache")
            print(f"replay {i+1} {' '.join(flags)} and both C profiles agree on "
                  f"{len(REFERENCE)} bytes and reject {len(bad)}/{len(bad)} changes")


if __name__ == "__main__":
    test()
