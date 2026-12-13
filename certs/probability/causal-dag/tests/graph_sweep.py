"""Compare both graph algorithms to a simple-path oracle on small DAGs."""

from itertools import product
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "python"))
from graphs import separated


def path_tests(parents, source, target):
    """Each path forbids certain observations and needs hits on certain sets."""
    n = len(parents)
    children = [[u for u in range(n) if parents[u] & (1 << v)] for v in range(n)]
    descendants = [1 << v for v in range(n)]
    for v in reversed(range(n)):
        for u in children[v]:
            descendants[v] |= descendants[u]

    pending = [(source,)]
    while pending:
        path = pending.pop()
        a = path[-1]
        if a == target:
            banned = 0
            needed = []
            for u, v, w in zip(path, path[1:], path[2:]):
                if v in children[u] and v in children[w]:
                    needed.append(descendants[v])
                else:
                    banned |= 1 << v
            yield banned, needed
        else:
            for b in range(n):
                if b not in path and (b in children[a] or a in children[b]):
                    pending.append((*path, b))


def main():
    if len(sys.argv) > 2:
        raise ValueError("usage: graph_sweep.py [C-driver]")
    answers = None
    if len(sys.argv) == 2:
        answers = subprocess.check_output([sys.argv[1]])
        if len(answers) != 167012:
            raise ValueError("incomplete C sweep")
    dags = queries = 0
    for n in range(1, 6):
        # Each possible parent is earlier in the given topological order.
        for parents in product(*(range(1 << v) for v in range(n))):
            dags += 1
            for source in range(n):
                for target in range(source):
                    paths = list(path_tests(parents, source, target))
                    x, y = 1 << source, 1 << target
                    for z in range(1 << n):
                        if z & (x | y):
                            continue
                        active = any(not z & banned and all(z & s for s in needed)
                                     for banned, needed in paths)
                        for left, right in ((x, y), (y, x)):
                            if separated(parents, left, right, z) == active:
                                raise ValueError(f"Python mismatch {parents} {left} {right} {z}")
                            if answers is not None and answers[queries] != ord("1") - active:
                                raise ValueError(f"C mismatch {parents} {left} {right} {z}")
                            queries += 1
    if (dags, queries) != (1099, 167012):
        raise ValueError("incomplete graph sweep")
    checked = "Python+C" if answers is not None else "Python"
    print(f"graph sweep passed {checked} dags={dags} ordered_queries={queries}")


if __name__ == "__main__":
    main()
