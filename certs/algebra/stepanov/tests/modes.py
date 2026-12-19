"""Regenerate, validate and attack every profile under three isolated interpreters."""

from hashlib import sha256
from pathlib import Path
import resource
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[1]
MODES = (("-I", "-B"), ("-I", "-O", "-B"), ("-I", "-B", "-W", "error"))


def main():
    logs = []
    for index, flags in enumerate(MODES, start=1):
        print("Running", *flags, file=sys.stderr, flush=True)
        log = b""
        for command in (("run.py", "replay"), ("tests/check.py", "build/check", "build/sanitize")):
            run = subprocess.run([sys.executable, *flags, *command], cwd=ROOT,
                                 check=True, stdout=subprocess.PIPE)
            log += run.stdout
        (ROOT / "build" / f"mode-{index}.txt").write_bytes(log)
        logs.append(log)
    if len(set(logs)) != 1:
        raise RuntimeError("stdout mismatch")
    peak = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    print(f"Peak child RSS {peak} KiB", file=sys.stderr)
    if peak >= 250*1024:
        raise RuntimeError("RSS budget exceeded")
    print(logs[0].decode(), end="")
    print("Three identical logs", sha256(logs[0]).hexdigest())


if __name__ == "__main__":
    main()
