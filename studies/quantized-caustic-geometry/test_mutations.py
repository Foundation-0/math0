"""Exercise the standalone checker on a good file and damaged copies."""

import json
import subprocess
import sys
import tempfile
from pathlib import Path


def check_copy(file, content, valid, label):
    file.write_bytes(content)
    flags = ["-I", "-B"]
    if sys.flags.optimize:
        flags.append("-O")
    if "error" in sys.warnoptions:
        flags.extend(["-W", "error"])
    script = Path(__file__).with_name("verify.py")
    result = subprocess.run([sys.executable, *flags, script, file], capture_output=True, check=False)
    if (result.returncode == 0) != valid or (not valid and b"ValueError" not in result.stderr):
        raise RuntimeError(f"unexpected verifier result for {label}: {result.stderr!r}")


def run():
    raw = Path(__file__).with_name("CERT.json").read_bytes()
    changes = [
        (("support", 2), "25/51"),
        (("cells", 7, 3), 200),
        (("fan", 1, 3), ["01", "02"]),
        (("fan", 0, 2), 2),
        (("fan", 1, 2), 2),
        (("fan", 0, 3), ["01", "02"]),
        (("walsh", 9, 5), "35/15"),
        (("roots", 4, 3), 725),
        (("roots", 8, 4), 3307),
        (("roots", 9, 5, 0), "1/4096"),
        (("charts", "exponential", 1, 2), 1056),
        (("charts", "rational", 1, 3), "512/529"),
        (("rounding", "gram_det", 1), "0"),
        (("rounding", "phase", 0), True),
    ]
    with tempfile.TemporaryDirectory() as directory:
        file = Path(directory) / "sample.json"
        check_copy(file, raw, True, "control")
        for path, value in changes:
            data = json.loads(raw)
            parent = data
            for key in path[:-1]:
                parent = parent[key]
            parent[path[-1]] = value
            changed = json.dumps(data, sort_keys=True, separators=(",", ":")) + "\n"
            check_copy(file, changed.encode(), False, path)
        check_copy(file, b'{"cells":[],' + raw[1:], False, "duplicate key")
        check_copy(file, b'{"extra":0,' + raw[1:], False, "extra key")
    print(f"PASS: control accepted and {len(changes)+2} mutations rejected")


if __name__ == "__main__":
    run()
