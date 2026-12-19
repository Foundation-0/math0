"""Time the same valid byte stream, with verification and parsing enabled."""

from pathlib import Path
import subprocess
import sys
from time import perf_counter_ns

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from diophantine import records
from diophantine.common import require


def measure(name, check, count):
    samples = []
    for _ in range(5):
        start = perf_counter_ns()
        check()
        samples.append(perf_counter_ns() - start)
    elapsed = sorted(samples)[2]
    print(f"{name} median {elapsed} ns for {count} records, "
          f"{elapsed//count} ns/record, {10**9*count//elapsed} records/s")


def main():
    data = list(records.replay(ROOT / "certs").values()) * 10
    stream = b"".join(data)

    def python_check():
        for record in data:
            records.verify(record)

    def native_check():
        result = subprocess.run([ROOT / "build" / exe, "--batch"], input=stream,
                                capture_output=True, check=True, timeout=90)
        require(result.stdout == b"verified\n" * len(data) and not result.stderr)

    measure("Python", python_check, len(data))
    for exe in ("check", "check-san"):
        measure(exe, native_check, len(data))


if __name__ == "__main__":
    main()
