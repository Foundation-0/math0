"""Run the complete release gates three times from isolated copies on Linux."""

from hashlib import sha256
import os
from pathlib import Path
from resource import RUSAGE_CHILDREN, getrusage
import shutil
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]


def replay():
    with TemporaryDirectory() as directory:
        root = Path(directory)
        manifest = ROOT/"SHA256SUMS"
        for entry in manifest.read_text().splitlines():
            _, name = entry.split("  ", 1)
            if Path(name).is_absolute() or ".." in Path(name).parts:
                raise ValueError("invalid manifest path")
            (root/name).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT/name, root/name)
        shutil.copyfile(manifest, root/manifest.name)
        env = dict(PATH=os.environ["PATH"], HOME=directory, TMPDIR=directory,
                   LC_ALL="C", TZ="UTC", CUDA_VISIBLE_DEVICES="", OMP_NUM_THREADS="1",
                   WEIGHTS="0")
        result = subprocess.run(["make", "-s", "check"], cwd=root, env=env,
                                stdout=subprocess.PIPE, check=True)
        digest = sha256(result.stdout)
        for file in sorted((root/"build").iterdir()):
            digest.update(file.name.encode() + b"\0" + sha256(file.read_bytes()).digest())
        return digest.hexdigest(), result.stdout


def main():
    baseline = None
    for i in range(3):
        current = replay()
        if baseline is not None and current != baseline:
            raise RuntimeError("replay bytes differ")
        baseline = current
        print(f"replay {i+1} sha256 {current[0]}", flush=True)
    for line in baseline[1].decode().splitlines():
        if not line.endswith(": OK"):
            print(line)
    rss = getrusage(RUSAGE_CHILDREN).ru_maxrss
    print(f"peak child RSS including compilation {rss} KiB")
    if rss >= 250*1024:
        raise RuntimeError("memory limit exceeded")


if __name__ == "__main__":
    main()
