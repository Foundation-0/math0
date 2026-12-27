"""Exercise both command-line verifiers with damaged copies of the shortest code."""
from pathlib import Path
from shutil import copyfile
from subprocess import run, PIPE
from tempfile import TemporaryDirectory
import sys

HERE = Path(__file__).resolve().parent


def main():
    content = (HERE.parent / "data" / "code37.txt").read_bytes()
    first, second, rest = content.split(b"\n", 2)
    damaged = bytearray(first)
    damaged[first.index(b"1")] = ord("0")
    damaged[first.index(b"0")] = ord("1")
    tests = {
        "truncated": content[38:],
        "short line": content[1:],
        "nonbinary": b"x"+content[1:],
        "wrong weight": content.replace(b"1", b"0", 1),
        "duplicate": first+b"\n"+first+b"\n"+rest,
        "distance two": first+b"\n"+damaged+b"\n"+rest,
    }
    count = 0
    with TemporaryDirectory() as folder:
        root = Path(folder)
        scripts = root / "scripts"
        data = root / "data"
        scripts.mkdir()
        data.mkdir()
        for file in (HERE.parent/"data").glob("code*.txt"):
            copyfile(file, data/file.name)
        for name, error in (("coordinates.py", b"RuntimeError:"), ("masks.py", b"ValueError:")):
            script = scripts / name
            copyfile(HERE/name, script)
            for options in ("-I -B", "-I -O -B", "-I -B -W error"):
                for damage, contents in tests.items():
                    (data/"code37.txt").write_bytes(contents)
                    p = run([sys.executable, *options.split(), str(script)], stdout=PIPE, stderr=PIPE)
                    if p.returncode != 1 or error not in p.stderr:
                        raise RuntimeError(name, options, damage, p.returncode, p.stderr)
                    count += 1
    print(count, "malformed inputs rejected")


if __name__ == "__main__":
    main()
