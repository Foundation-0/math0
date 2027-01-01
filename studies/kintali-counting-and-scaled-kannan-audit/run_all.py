"""Run the three CPU checks serially without changing interpreter flags."""
import os
os.environ["CUDA_VISIBLE_DEVICES"] = ""
import ast
from pathlib import Path
from runpy import run_path
from time import monotonic


def main():
    base = Path(__file__).resolve().parent
    start = monotonic()
    for name in ("run_all.py", "audit_seams_1_2.py", "audit_seams_3_4.py",
                 "verify_matching_and_conv.py"):
        path = base / name
        if any(isinstance(x, ast.Assert) for x in ast.walk(ast.parse(path.read_bytes()))):
            raise RuntimeError(f"{name} contains a removable test")
        if name != "run_all.py":
            print(name, flush=True)
            run_path(str(path), run_name="__main__")
    print(f"PASS in {monotonic()-start:.2f}s")


if __name__ == "__main__":
    main()
