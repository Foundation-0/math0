"""Inject one source change at a time and require a specific mathematical failure."""

from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

import checker
from checker import require
from graphs import catalogue
import oracle


CHANGES = (
    ("divisor[i] - sum", "divisor[i] + sum", "transfer"),
    ("remaining[v] -= weight", "remaining[v] -= 1", "multiplicity"),
    ("remaining[v] < 0", "remaining[v] <= 0", "strict boundary"),
    ("waves[u] + 1", "waves[u] + 2", "multiplicity"),
    ("d = [-1] * graph.n", "d = [0] * graph.n", "orientation divisor"),
    ("reduced[self.q] < 0", "reduced[self.q] <= 0", "false blocker"),
    ("rank=degree-1", "rank=degree", "incomplete lower bound"),
    ("wins=lower", "wins=lower[1:]", "incomplete lower bound"),
    ("chips=list(chips)", "chips=list(chips)[1:]", "invalid removal"),
)


def probe(module):
    g = catalogue()["double"]
    d, f = [-1, 1], [1, 0]
    require(module.apply(g, d, f) == checker.fire(g, d, f), "transfer")
    require(module.burn(g, d, 0) == checker.waves(g, 0, d), "multiplicity")
    require(module.burn(g, [0, 2], 0) == checker.waves(g, 0, [0, 2]), "strict boundary")
    require(module.orientation(g, [0, 1]) == checker.orientation(g, [0, 1]), "orientation divisor")
    checker.rank(g, 0, module.Reducer(g, 0).rank([1, 0]))


def main():
    probe(oracle)
    source = (ROOT / "oracle.py").read_text(encoding="utf-8")
    killed = 0
    with TemporaryDirectory() as directory:
        for i, (old, new, reason) in enumerate(CHANGES):
            require(source.count(old) == 1, f"ambiguous substitution for {old}")
            path = Path(directory) / f"mutant_{i}.py"
            path.write_text(source.replace(old, new), encoding="utf-8")
            spec = spec_from_file_location(path.stem, path)
            mutant = module_from_spec(spec)
            spec.loader.exec_module(mutant)
            try:
                probe(mutant)
            except ValueError as exc:
                if str(exc) != reason:
                    raise
                killed += 1
            else:
                raise ValueError(f"undetected change to {old}")
    print(f"Python source mutations killed={killed}/{len(CHANGES)} (100%)")


if __name__ == "__main__":
    main()
