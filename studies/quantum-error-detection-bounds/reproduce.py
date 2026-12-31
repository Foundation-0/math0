"""Run the isolated parity audit and update the public replay logs."""
from pathlib import Path
from hashlib import sha256
import os
import subprocess
import sys

root = Path(__file__).resolve().parent
env = dict(os.environ, CUDA_VISIBLE_DEVICES="", PYTHONDONTWRITEBYTECODE="1")
modes = (("-I", "-B"), ("-I", "-O", "-B"), ("-I", "-B", "-W", "error"))
logs = {"verify_quantum_codes.py": "verification.txt",
        "mutate_quantum_codes.py": "mutation_audit.txt",
        "audit_comparisons.py": "comparisons.txt",
        "crosscheck_balance.py": "balance.txt",
        "independent_quantum_codes_recheck.py": "independent_recheck.txt",
        "check_boundaries.py": "boundary_audit.txt"}


def snapshot():
    return {p.name: p.read_bytes() for p in (root / "certificates").glob("*.json")}


def main():
    meta = [sys.version.splitlines()[0], "CPU only"]
    # Rebuild in a temporary directory to keep the archive under test intact.
    from tempfile import TemporaryDirectory
    with TemporaryDirectory(dir=root) as folder:
        stage = Path(folder)
        for script in ("verify_quantum_codes.py", "generate_quantum_codes.py"):
            (stage / script).write_bytes((root / script).read_bytes())
        subprocess.run([sys.executable, "-I", "-B", "generate_quantum_codes.py"],
                       cwd=stage, env=env, check=True)
        rebuilt = {p.name: p.read_bytes() for p in (stage / "certificates").glob("*.json")}
        if rebuilt != snapshot():
            raise RuntimeError("certificate regeneration mismatch")
        meta.append("Byte-identical regenerated certificates "+str(len(rebuilt)))
    for script, log in logs.items():
        streams = []
        for flags in modes:
            result = subprocess.run([sys.executable, *flags, script], cwd=root,
                                    capture_output=True, env=env)
            if result.returncode or result.stderr or not result.stdout:
                raise RuntimeError((script, flags, result.returncode, result.stderr))
            streams.append(result.stdout)
            meta.append(" ".join(("python3", *flags, script, "exit=0", "stderr=0",
                                  "stdout_sha256="+sha256(result.stdout).hexdigest())))
        if len(set(streams)) != 1:
            raise RuntimeError("parity failed for "+script)
        (root / log).write_bytes(streams[0])
        print("PASS", script, "3 identical stdout streams and empty stderr")
    (root / "parity.txt").write_text("\n".join(meta)+"\n", encoding="utf8")


if __name__ == "__main__":
    main()
