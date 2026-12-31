"""Run the complete offline verifier in all requested modes and compare bytes."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys

os.environ["CUDA_VISIBLE_DEVICES"] = ""
ROOT = Path(__file__).resolve().parent
MODES = ("-I -B","-I -O -B","-I -B -W error")


def run(flags):
    cmd = [sys.executable,*flags.split(),"verify_interconnects_cages_exact.py"]
    result = subprocess.run(cmd,cwd=ROOT,capture_output=True,check=False)
    if result.returncode or result.stderr:
        sys.stderr.buffer.write(result.stdout+result.stderr)
        raise RuntimeError(f"verifier failed {flags}, status {result.returncode}")
    return result.stdout


def main():
    with ThreadPoolExecutor(max_workers=3) as pool:
        traces = list(pool.map(run,MODES))
    if len(set(traces)) != 1:
        raise RuntimeError("interpreter transcripts differ")
    transcript = traces[0]
    header = "Interconnect and cage CPU-only parity, CUDA_VISIBLE_DEVICES empty\n"
    for flags,out in zip(MODES,traces):
        header += f"python {flags} verify_interconnects_cages_exact.py   exit 0   stdout SHA256 {sha256(out).hexdigest()}\n"
    data = header.encode()+b"Byte-identical stdout, empty stderr. Common transcript follows.\n\n"+transcript
    (ROOT/"R4.txt").write_bytes(data)
    print(header,end="")
    print(transcript.decode().splitlines()[-2])


if __name__=="__main__":
    main()
