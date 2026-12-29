"""Check each selected binary matrix scheme for one-axis support optimality."""
import csv
import os
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

root = Path(__file__).resolve().parent
with TemporaryDirectory(dir=root) as work:
    binary = Path(work) / "basis"
    run(["g++","-std=c++17","-O3","-march=native","basis.cpp","-o",binary],
        env=dict(os.environ,TMPDIR=work),check=True,cwd=root)
    with (root / "orbits.csv").open("w",newline="") as out:
        writer = csv.writer(out,lineterminator="\n")
        writer.writerow(["file","before","after","lift","nodes"])
        for f in sorted((root / "verified").glob("MM*.f2")):
            task = run([binary,f,f.stem[2:5],Path(work)/f.stem],
                       capture_output=True,text=True,check=True)
            initial, final, status, nodes = task.stdout.split()
            if initial!=final:
                raise ValueError(f"improving coordinate found for {f.name}")
            writer.writerow([f.name,initial,final,status,nodes])
