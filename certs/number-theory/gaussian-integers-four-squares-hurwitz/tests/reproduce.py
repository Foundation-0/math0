"""Regenerate every byte three times, in fresh isolated interpreters."""

from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

reference = Path("certificates")
expected = {p.name: p.read_bytes() for p in reference.iterdir()}
stdout = None
with TemporaryDirectory(dir="build") as temp:
    for index, mode in enumerate((["-B"], ["-O", "-B"], ["-B", "-W", "error"])):
        dest = Path(temp) / str(index)
        dest.mkdir()
        binary = Path(temp) / f"batch-{index}"
        proc = subprocess.run([sys.executable, "-I", *mode, "oracle.py",
                               "--write", dest, binary], check=True, stdout=subprocess.PIPE)
        generated = {p.name: p.read_bytes() for p in dest.iterdir()}
        if expected != generated:
            raise SystemExit(f"certificate or manifest changed under {mode}")
        if index == 0:
            stdout = proc.stdout
        if stdout != proc.stdout or binary.read_bytes() != Path("build/batch.bin").read_bytes():
            raise SystemExit(f"output or batch changed under {mode}")
    print(stdout.decode("ascii").strip())
    print("PASS three isolated modes, identical tables, SHA256SUMS, batch and stdout")
