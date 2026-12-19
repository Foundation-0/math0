"""Run from the repository root. Only write inside the build directory."""

import runpy

oracle = runpy.run_path("oracle.py")
files, data = oracle["artifacts"]()
files["batch.bin"] = data
for name, content in files.items():
    with open("build/" + name, "wb") as stream:
        stream.write(content)
