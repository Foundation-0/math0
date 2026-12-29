"""Generate the public split-prime data and the independence matrices."""

from pathlib import Path
import json
import runpy

if __name__ == "__main__":
    d = runpy.run_path(str(Path(__file__).with_name("verify_a380592_exact.py")))
    proof = [d["B"]["verify_curve"](item) for item in d["curves"]()]
    print(json.dumps(proof, indent=2))
