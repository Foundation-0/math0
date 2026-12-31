"""From the study root, run the two independent arithmetic checks and attack their inputs."""

from pathlib import Path
from hashlib import sha256
import subprocess
from tempfile import TemporaryDirectory
import sys


def run(args, expected=0):
    result = subprocess.run(args, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if result.returncode != expected or result.stderr:
        raise RuntimeError((args, result.returncode, result.stderr[:600]))
    return result.stdout


def mutations(raw):
    data = raw.decode("ascii").splitlines()
    rows = [s.split(" ") for s in data]

    def change(i, j, new):
        row = rows[i].copy()
        row[j] = str(new)
        return ("\n".join(data[:i] + [" ".join(row)] + data[i + 1 :]) + "\n").encode()

    yield "wrong-table-endpoint", change(0, 4, int(rows[0][4]) + 1)
    yield "wrong-claim", change(1, 5, int(rows[1][5]) - 1)
    yield "wrong-shortening", change(1, 7, 1)
    yield "negative-multiplier", change(0, 12, -1)
    yield "shifted-spectral-weight", change(0, 12, int(rows[0][12]) + 1)
    yield "smaller-maximum", change(0, 10, int(rows[0][10]) - 1)
    yield "changed-occupancy", change(0, 8, int(rows[0][8]) + 1)
    yield "wrong-degree", change(0, 11, 0)
    yield "weakened-projection", change(0, 9, 1)
    yield "broken-last-digit", change(-1 + len(rows), -1, int(rows[-1][-1]) + 1)
    yield "missing-final-row", raw[: -(len(data[-1]) + 1)]
    yield "extra-row", raw + data[0].encode() + b"\n"
    yield "infeasible-intercept", change(2, 11, int(rows[2][11]) + 1)
    yield "false-extension-cutoff", change(2, 12, 0)
    yield "changed-parent-coefficient", change(2, 9, int(rows[2][9]) + 1)
    yield "invalid-extension-weight", change(2, 13, 0)


def main():
    fp = Path("certificates.txt")
    raw = fp.read_bytes()
    if (
        run([sys.executable, "-I", "-B", "render.py", str(fp)])
        != Path("lean/Records.lean").read_bytes()
    ):
        raise ValueError("declarations differ")
    print("declarations match the certificate stream byte for byte")
    with TemporaryDirectory(dir=".") as folder:
        exe = str(Path(folder) / "verify")
        cmd = [
            "g++",
            "-std=c++17",
            "-O3",
            "-Wall",
            "-Wextra",
            "-Werror",
            "verify/check.cpp",
            "-lgmpxx",
            "-lgmp",
            "-o",
            exe,
        ]
        run(cmd)
        print(" ".join(cmd[:-1]), "temporary-executable RC=0")
        modes = [["-I", "-B"], ["-I", "-O", "-B"], ["-I", "-B", "-W", "error"]]
        checks = [("C++17", [exe])]
        checks += [
            ("python3 " + " ".join(mode), [sys.executable, *mode, "verify/check.py"])
            for mode in modes
        ]
        ref = None
        for name, args in checks:
            answer = run(args + [str(fp)])
            if ref is not None and answer != ref:
                raise ValueError("output mismatch")
            ref = answer
            print(
                name,
                "RC=0",
                len(answer.splitlines()),
                "rows SHA256",
                sha256(answer).hexdigest(),
            )
        test = Path(folder) / "altered"
        count = 0
        for label, altered in mutations(raw):
            if altered == raw:
                raise ValueError("empty mutation")
            test.write_bytes(altered)
            for _, args in checks:
                run(args + [str(test)], 1)
                count += 1
            print(label, "rejected by all four invocations with RC=1")
        print(count, "rejections")
        print("q n d w table proved route [diagonal maximum margin | symbol parent]")
        print(ref.decode("ascii"), end="")


if __name__ == "__main__":
    main()
