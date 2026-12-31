"""Recreate the numbered verbatim excerpts and explicit reference list."""

from hashlib import sha256
from pathlib import Path
import re
import sys

DIGEST = "a662cbbd56ad64324d16bd596c1aefd145dbedad208b189cec1fde0b36736ee4"
RANGES = [
    (155, 170),
    (193, 203),
    (298, 507),
    (772, 894),
    (1124, 1169),
    (1705, 1750),
    (1882, 5650),
    (5702, 5722),
    (8044, 8162),
]


def extract(source, dest):
    raw = source.read_bytes()
    if not sha256(raw).hexdigest() == DIGEST:
        raise RuntimeError("Unexpected version of the TeX source")
    lines = [""] + raw.decode("utf-8").splitlines(keepends=True)
    loc = {
        key: i for i, line in enumerate(lines) for key in re.findall(r"\\label\{([^}]+)\}", line)
    }
    loc.update(
        {
            "cite " + key: i
            for i, line in enumerate(lines)
            for key in re.findall(r"\\bibitem(?:\[[^]]*\])?\{([^}]+)\}", line)
        }
    )
    pattern = re.compile(
        r"\\(?:Cref|cref|eqref|ref|pageref)\{([^}]+)\}"
        r"|\\Crefrange\{([^}]+)\}\{([^}]+)\}"
        r"|\\hyperref\[([^]]+)\]"
        r"|\\cite(?:\[[^]]*\])?\{([^}]+)\}"
    )
    excerpts, refs = [], ["use_line\ttarget_line\tlabel_or_bibliography_key\tTeX\n"]
    for start, end in RANGES:
        body = "".join(lines[start : end + 1])
        excerpts.extend(f"{i}\t{lines[i]}" for i in range(start, end + 1))
        for match in pattern.finditer(body):
            pos = start + body.count("\n", 0, match.start())
            for group in filter(None, match.groups()):
                for item in group.split(","):
                    key = ("cite " if match[5] else "") + item.strip()
                    expr = " ".join(match[0].split())
                    refs.append(f"{pos}\t{loc[key]}\t{key}\t{expr}\n")
        if not len(list(pattern.finditer(body))) == len(
            re.findall(r"\\(?:Cref|cref|eqref|ref|pageref|Crefrange|hyperref|cite)\b", body)
        ):
            raise RuntimeError(f"Unresolved reference in range starting at {start}")
    dest.mkdir(exist_ok=True)
    (dest / "source_lines.txt").write_bytes("".join(excerpts).encode())
    (dest / "references.tsv").write_bytes("".join(refs).encode())


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("Usage: extract_source.py PAPER.tex DESTINATION")
    extract(Path(sys.argv[1]), Path(sys.argv[2]))
