"""Construct the proof corpus deterministically and emit it on stdout."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))

from graphs import graph_records
from iv import iv_records
from scm import scm_records
from twins import twin_records


if __name__ == "__main__":
    for generator in (graph_records, scm_records, twin_records, iv_records):
        for line in generator():
            sys.stdout.buffer.write(line.encode("ascii") + b"\n")
