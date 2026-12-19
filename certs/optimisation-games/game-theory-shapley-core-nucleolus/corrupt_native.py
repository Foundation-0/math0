"""Drive the native verifier with malformed records and false oracles."""

import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory


def main(executable, fixture):
    lines = fixture.read_text(encoding="ascii").splitlines()
    valid = lines[1].split()
    n = int(valid[0])
    size = 1 << n
    bad = ["", "0", "4097", "1\n3", "1\n3 0 x", "1\n" + lines[1] + "\n0"]
    for index, replacement in [
        (0, "2"), (0, "7"), (1, "1"), (2, "-100000001"), (2, "9" * 100),
        (size + 1, "100000001"), (-5, "-1000001"), (-4, "0"), (-1, "2"),
    ]:
        fields = valid.copy()
        fields[index] = replacement
        bad.append("1\n" + " ".join(fields))
    # Alter in-range answers for excess, scaled Shapley and all predicates.
    for index in (1 + size + n, 1 + 2 * size + n, -3, -2, -1):
        fields = valid.copy()
        fields[index] = str(int(fields[index]) ^ 1)
        bad.append("1\n" + " ".join(fields))
    with TemporaryDirectory() as temp:
        path = Path(temp) / "bad.txt"
        for i, payload in enumerate(bad):
            path.write_text(payload + "\n", encoding="ascii")
            result = subprocess.run([executable, path], capture_output=True, timeout=10, check=False)
            if result.returncode != 1 or b"native verification failed" not in result.stderr:
                raise RuntimeError(f"unexpected native response to fault {i}: {result.stderr!r}")
    print(f"native input mutations rejected={len(bad)}")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve(), Path(sys.argv[2]))
