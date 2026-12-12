"""Fresh, offline builds from the manifest. Compare the actual run bytes."""

from hashlib import sha256
import os
from pathlib import Path
import resource
import subprocess
import tempfile


def replay(directory):
    root = Path(directory)
    manifest = Path("SHA256SUMS").read_bytes()
    (root / "SHA256SUMS").write_bytes(manifest)
    for entry in manifest.decode("ascii").splitlines():
        digest, name = entry.split("  ", 1)
        src = Path(name)
        if src.is_absolute() or ".." in src.parts or src.is_symlink():
            raise ValueError("unexpected manifest path")
        data = src.read_bytes()
        if sha256(data).hexdigest() != digest:
            raise ValueError(f"mismatch in {name}")
        (root / name).parent.mkdir(parents=True, exist_ok=True)
        (root / name).write_bytes(data)

    env = dict(PATH=os.environ["PATH"], HOME=directory, TMPDIR=directory, LC_ALL="C",
               CUDA_VISIBLE_DEVICES="", OMP_NUM_THREADS="1", WEIGHTS="0")
    result = subprocess.run(["make", "--no-print-directory", "-s", "check"], env=env,
                            cwd=root, stdout=subprocess.PIPE, check=True)
    outputs = [manifest, result.stdout]
    for item in ("examples", "parity", "mutations"):
        outputs.append((root / f"build/{item}.bin").read_bytes())
    return b"".join(len(part).to_bytes(8, "big") + part for part in outputs)


def main():
    baseline = None
    for trial in range(1, 4):
        with tempfile.TemporaryDirectory() as d:
            data = replay(d)
        if baseline is None:
            baseline = data
        if data != baseline:
            raise RuntimeError("replay bytes differ")
        print(f"replay {trial} bytes {len(data)} sha256 {sha256(data).hexdigest()}", flush=True)
    peak = max(resource.getrusage(x).ru_maxrss
               for x in (resource.RUSAGE_SELF, resource.RUSAGE_CHILDREN))
    print(f"Linux peak per process {peak} KiB")
    if peak >= 250 * 1024:
        raise RuntimeError("memory budget exceeded")


if __name__ == "__main__":
    main()
