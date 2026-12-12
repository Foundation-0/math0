"""Batch wall time with integer clocks. Verification must succeed on every run."""

from pathlib import Path
import subprocess
import sys
from time import perf_counter_ns

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from positivity.corpus import corpus


def elapsed(argv, batch, verdicts):
    start = perf_counter_ns()
    p = subprocess.run(argv, input=batch, capture_output=True, check=True)
    duration = perf_counter_ns() - start
    if p.stdout != verdicts or p.stderr:
        raise RuntimeError("timing run produced unexpected output")
    return duration


def high_water(binary, data, expected):
    """Read the resident high-water mark of the running C executable on Linux."""
    if not Path("/proc/self/status").is_file():
        return
    # Force buffered input and output through many complete records. Keep stdin
    # open until the sample to avoid measuring the launching interpreter.
    with subprocess.Popen([binary], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
        proc.stdin.write(data * 32)
        proc.stdin.flush()
        prefix = proc.stdout.read(4096)
        status = Path(f"/proc/{proc.pid}/status").read_text().splitlines()
        rest, _ = proc.communicate()
        if proc.returncode or prefix + rest != expected * 32:
            raise RuntimeError("memory probe failed")
        rss = next(int(line.split()[1]) for line in status if line.startswith("VmHWM:"))
        print(f"C process peak RSS after warm-up {rss} KiB")


def main(binary):
    rows = corpus()
    data = "".join(row.line + "\n" for row in rows).encode()
    expected = "".join(row.expected + "\n" for row in rows).encode()
    repeats = 1024
    count = repeats * len(rows)
    elapsed([binary], data, expected)
    for label, args, copies in (("stream", [], repeats), ("parsed", ["--repeat", str(repeats)], 1)):
        batch, verdicts = data * copies, expected * copies
        samples = sorted(elapsed([binary, *args], batch, verdicts) for _ in range(5))
        ns = (samples[2] + count//2) // count
        print(f"{label} median {ns//1000}.{ns%1000:03d} µs/certificate "
              f"({count} per batch, five batches, wall ns {samples})")
    high_water(binary, data, expected)


if __name__ == "__main__":
    main(sys.argv[1])
