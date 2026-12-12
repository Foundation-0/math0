"""Validate each proof before committing its bytes to the verification digest."""

import hashlib
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))

from common import Reader, require
from graphs import verify_graph
from iv import verify_iv
from scm import verify_scm
from twins import verify_twin


CASES = (
    ("GRAPH", verify_graph, """
        cycle_loop cycle_triangle chain_open chain_blocked fork_open fork_blocked
        collider_closed collider_open collider_descendant simpson_crude simpson_adjusted
        mbias_empty mbias_adjusted front_confounding front_r1 front_r2_x front_r2_xm
        front_r3_x front_r3_m front_r2_m napkin_adjust napkin_exchange napkin_delete
        sets_closed sets_open"""),
    ("SCM", verify_scm, "chain fork collider descendant simpson mbias front napkin"),
    ("TWIN", verify_twin, "bow manski0 manski1"),
    ("IV", verify_iv, "partial positive point falsify-00 falsify-01 falsify-10 falsify-11"),
)


def verify(stream):
    digest = hashlib.sha256()
    for kind, check, names in CASES:
        for name in names.split():
            try:
                raw = stream.readline(8193)
                require(len(raw) <= 8192 and raw.endswith(b"\n"), "line length or missing LF")
                line = raw[:-1].decode("ascii")
                require(line.isprintable(), "control character")
                r = Reader(line)
                require(r.take() == kind and r.take() == name, "wrong record")
                check(name, r)
                r.finish()
                digest.update(raw)
            except ValueError as exc:
                raise ValueError(f"{kind} {name} - {exc}") from exc
    require(not stream.read(1), "trailing data")
    return digest.hexdigest()


if __name__ == "__main__":
    try:
        require(len(sys.argv) <= 2, "usage: verify.py [corpus]")
        with open(sys.argv[1] if len(sys.argv) == 2 else "certs/corpus.txt", "rb") as file:
            print(verify(file))
    except (OSError, ValueError) as error:
        sys.exit(f"rejected - {error}")
