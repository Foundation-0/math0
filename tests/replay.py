"""Build from manifest files alone, in three independent working directories."""

import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]


def replay():
    manifest = ROOT / "SHA256SUMS"
    names = [line.split("  ", 1)[1] for line in manifest.read_text().splitlines()]
    if not names or len(set(names)) != len(names):
        raise RuntimeError("invalid file list")
    with TemporaryDirectory() as base:
        parent = Path(base)
        work = parent / "source"
        work.mkdir()
        for name in names + [manifest.name]:
            src, dest = ROOT / name, work / name
            if not src.resolve().is_relative_to(ROOT) or not dest.resolve().is_relative_to(work):
                raise ValueError("manifest path outside source tree")
            dest.parent.mkdir(exist_ok=True, parents=True)
            shutil.copyfile(src, dest)
        env = dict(PATH=os.environ["PATH"], HOME=base, TMPDIR=base, LC_ALL="C",
                   CUDA_VISIBLE_DEVICES="", WEIGHTS="0")
        for key in ("CC", "PYTHON"):
            if key in os.environ:
                env[key] = os.environ[key]

        def capture(args, data=b""):
            return subprocess.run(args, cwd=work, env=env, input=data,
                                  stdout=subprocess.PIPE, check=True).stdout

        results = capture(["make", "-s", "check"])
        command = [sys.executable, "-I", "-B", "-W", "error", "cert.py"]
        records = capture([*command, "examples"])
        report = capture([*command, "report"])
        verdicts = [capture(["build/" + binary], records)
                    for binary in ("positivity_cert", "positivity_cert_san")]
        if not results or not records or not report or not verdicts[0] or verdicts[0] != verdicts[1]:
            raise RuntimeError("incomplete replay or inconsistent verdicts")
        return b"\x00".join([results, records, report, *verdicts])


if __name__ == "__main__":
    previous = None
    for i in range(1, 4):
        output = replay()
        if previous is not None and output != previous:
            raise RuntimeError("replay bytes differ")
        print(f"Replay {i}, {len(output)} bytes, SHA-256 {hashlib.sha256(output).hexdigest()}",
              flush=True)
        previous = output
