"""Black box rejection tests. The subprocesses read ordinary witness files."""
from pathlib import Path
import shutil
import subprocess
import sys


def variants(raw):
    lines = raw.splitlines(keepends=True)
    rows = [list(map(int, line.split())) for line in lines]
    yield "removed row", b"".join(lines[1:])
    yield "extra field", lines[0][:-1] + b" 500\n" + b"".join(lines[1:])
    yield "positive origin", b"1" + raw[1:]
    yield "missing newline", raw[:-1]
    yield "alternate spelling", b"0" + raw
    yield "unexpected byte", raw + b"\x00"
    yield "extra row", raw + lines[0]

    def edit(i, j, value):
        changed = [r[:] for r in rows]
        changed[i][j] = value
        return "".join(" ".join(map(str, r)) + "\n" for r in changed).encode()

    yield "equal neighbours", edit(0, 1, 0)
    i = max(range(len(rows)), key=lambda t: rows[t][-1])
    yield "overshoot", edit(i, -1, rows[i][-1] + 1)
    yield "shorter maximum", edit(i, -1, rows[i][-1] - 1)
    z = 1 if i != 1 else 0
    copy = lines[:]
    copy[z] = lines[i]
    yield "duplicate ruler", b"".join(copy)
    # The final two examples keep every row strictly increasing and preserve the scope.
    for h, r in enumerate(rows):
        if 2 * r[1] < r[3] and 2 * r[1] != r[2]:
            yield "same row collision", edit(h, 2, 2 * r[1])
            break
    else:
        raise RuntimeError("missing local test")
    for h, r in enumerate(rows):
        if h != i and r[1] < rows[i][2]:
            yield "different row collision", edit(i, 1, r[1])
            break
    else:
        raise RuntimeError("missing global test")


def exercise(work):
    home = Path(__file__).resolve().parent
    data = home.parent / "data"
    dirty = work / "damaged"
    shutil.copytree(data, dirty)
    runners = [([str(work / "check")], b"Rejected by C++")]
    for script, message in (("direct.py", b"Rejected by pairs"),
                            ("shifts.py", b"Shift audit rejected")):
        for flags in (["-I", "-B"], ["-I", "-O", "-B"], ["-I", "-B", "-W", "error"]):
            runners.append(([sys.executable, *flags, str(home / script)], message))
    damaged = 0
    for path in sorted(data.iterdir()):
        original = path.read_bytes()
        destination = dirty / path.name
        for label, content in variants(original):
            if content == original:
                raise RuntimeError(label)
            destination.write_bytes(content)
            damaged += 1
            for command, prefix in runners:
                proc = subprocess.run([*command, str(dirty)], capture_output=True, timeout=30)
                if proc.returncode != 1 or not proc.stderr.startswith(prefix):
                    raise ValueError((path.name, label, command, proc.returncode, proc.stderr))
                if "collision" in label and not any(word in proc.stderr for word in
                                                     (b"collision", b"recurs", b"correlation")):
                    raise ValueError((label, "wrong reason", proc.stderr))
        destination.write_bytes(original)
    print(f"Rejected {damaged} altered inputs in {damaged * len(runners)} tests")


if __name__ == "__main__":
    exercise(Path(sys.argv[1]).resolve())
