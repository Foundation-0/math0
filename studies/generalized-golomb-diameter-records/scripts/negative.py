"""Check that the two standalone readers reject damaged witness files."""
import subprocess
import sys
import tempfile
from pathlib import Path

root = Path(__file__).resolve().parent.parent
lines = (root / "data/rulers.txt").read_bytes().splitlines(keepends=True)
first = lines[0].decode("ascii").split()


def altered(words):
    return (" ".join(words) + "\n").encode("ascii") + b"".join(lines[1:])


cases = {
    "missing cell": b"".join(lines[1:]),
    "extra cell": b"".join(lines + lines[:1]),
    "wrong cap": altered(["3"] + first[1:]),
    "short ruler": altered(first[:-1]),
    "wrong endpoint": altered(first[:-1] + ["147"]),
    "out of range": altered(first[:-1] + ["149"]),
    "duplicate": altered(first[:5] + ["0"] + first[6:]),
    "unsorted": altered(first[:5] + first[5:7][::-1] + first[7:]),
    "collision": altered(first[:4] + list(map(str, range(19))) + ["148"]),
    "malformed number": altered(first[:6] + ["3.0"] + first[7:]),
}
with tempfile.TemporaryDirectory() as tmp:
    path = Path(tmp) / "changed.txt"
    for check in ("enumerate_pairs.py", "correlate.py"):
        for options in (["-I", "-B"], ["-I", "-O", "-B"], ["-I", "-B", "-W", "error"]):
            command = [sys.executable, *options, str(root / "scripts" / check)]
            subprocess.run(command, check=True)
            for label, content in cases.items():
                path.write_bytes(content)
                result = subprocess.run([*command, str(path)], capture_output=True, check=False)
                if result.returncode != 1 or not any(
                    kind in result.stderr for kind in (b"ValueError:", b"RuntimeError:")
                ):
                    raise SystemExit(f"unexpected result for {check}, {options}, {label}")
print("All 60 negative tests rejected the changed input")
