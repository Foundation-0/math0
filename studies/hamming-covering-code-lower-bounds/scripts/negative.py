"""Require both programs to reject four deliberately changed certificates."""
import subprocess
import sys
import tempfile
from pathlib import Path

root = Path(__file__).resolve().parents[1]
snapshot = root / "evidence" / "baselines.json"
original = (root / "data" / "bounds.tsv").read_text(encoding="ascii").splitlines()
with tempfile.TemporaryDirectory(dir=root) as temporary:
    file = Path(temporary) / "altered.tsv"
    for field in ("lower", "D", "previous", "missing row"):
        lines = original.copy()
        if field == "missing row":
            lines.pop()
        else:
            column = lines[0].split("\t").index(field)
            cells = lines[1].split("\t")
            cells[column] = str(int(cells[column])+1)
            lines[1] = "\t".join(cells)
        file.write_text("\n".join(lines)+"\n", encoding="ascii")
        for command in ([sys.argv[1]], [sys.executable, "-I", "-O", "-B", root/"scripts"/"oracle.py"]):
            proc = subprocess.run([*command, file, snapshot], capture_output=True, check=False)
            if proc.returncode != 1 or not (b"FAIL " in proc.stderr or b"ValueError" in proc.stderr):
                raise ValueError((field,proc.returncode,proc.stdout,proc.stderr))
        print("Both checkers rejected", field)
