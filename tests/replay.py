"""Replay from independent empty directories, without any example data."""

from hashlib import sha256
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]


def expect(cmd, work, payload, success, expected):
    env = dict(os.environ, HOME=str(work), TMPDIR=str(work))
    result = subprocess.run(cmd, input=payload, capture_output=True, cwd=work, env=env)
    if result.returncode != (0 if success else 1) or result.stdout != expected:
        raise ValueError((cmd, result.returncode, result.stderr[:300]))
    if success and result.stderr or not success and not result.stderr.startswith(b"REJECT "):
        raise ValueError(f"unexpected diagnostics {result.stderr!r}")
    return result.stdout


def replay():
    oracle = (ROOT / "examples/catalogue.txt").read_bytes()
    examples = (ROOT / "docs/CHECKS.md").read_bytes().split(b"~~~text\n")[1].split(b"~~~")[0]
    altered = oracle.replace(b" 16 15\n", b" 15 15\n", 1)
    if altered == oracle:
        raise ValueError("no Ingleton row")
    for i, extra in enumerate(([], ["-O"], ["-W", "error"])):
        with TemporaryDirectory() as tmp:
            path = Path(tmp)
            work = path / "work"
            work.mkdir()
            shutil.copyfile(ROOT / "cert.py", path / "cert.py")
            shutil.copytree(ROOT / "matroid_certs", path / "matroid_certs")
            commands = [[sys.executable, "-I", "-B", *extra, path / "cert.py"]]
            for binary in ("matroid_cert", "sanitized"):
                shutil.copy(ROOT / "build" / binary, path)
                commands.append([path / binary])
            for command in commands:
                expect([*command, "check"], work, examples, True, b"ACCEPT\n" * 4)
                data = expect(command, work, b"", True, oracle)
                expect([*command, "verify"], work, data, True, b"ACCEPT\n")
                reject = (altered, oracle[:-1], oracle + b"\n")[i]
                expect([*command, "verify"], work, reject, False, b"")
            if list(work.iterdir()) or list(path.rglob("*.pyc")):
                raise ValueError("side effects during replay")
    print("three isolated replays, three engines,", len(oracle), "bytes,", sha256(oracle).hexdigest())


if __name__ == "__main__":
    replay()
