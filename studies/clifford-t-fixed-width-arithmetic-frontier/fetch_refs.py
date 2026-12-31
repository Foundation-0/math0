import hashlib
import json
import subprocess
from pathlib import Path
from urllib.parse import quote

NAMES = (
    "qcla_adder_10 qcla_com_7 mod5_4 adder_8 csum_mux_9 ham15-low ham15-med rc_adder_6 mod_mult_55 mod_red_21 qcla_mod_7 vbe_adder_3".split()
    + [f"gf2^{m}_mult" for m in range(4, 11)]
)
base = "https://raw.githubusercontent.com/meamy/feynman/cbf70f6ba1dd743c929f838cf1482f83407ee170/benchmarks/qc/"
if __name__ == "__main__":
    manifest = {}
    for name in NAMES:
        url = base + quote(name) + ".qc"
        data = subprocess.check_output(["curl", "-fsSL", "--retry", "2", url])
        digest = hashlib.sha256(data).hexdigest()
        if not b"BEGIN" in data or not b"END" in data:
            raise ValueError(name)
        Path("refs", name + ".qc").write_bytes(data)
        manifest[name] = [url, digest]
        print(name, len(data.splitlines()[0].split()) - 1, digest, flush=True)
    Path("refs/pins.json").write_text(json.dumps(manifest, indent=2) + "\n")
