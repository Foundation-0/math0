"""Single-edit source tests for arithmetic and combinatorial logic.

Each row specifies an original expression, an alternative and a witness.
Verifier faults must turn acceptance into an explicit failed proof check.
For a producer fault the original verifier must reject the emitted proof.
The Karp recurrence also has a direct numerical oracle from the certified
cycle, so it can be tested before cycle extraction. No exception arising
from arithmetic, indexing, compilation or an unanticipated code path counts.
"""

from functools import lru_cache
from pathlib import Path

from tropical import encode, verify
from tropical.io import Reader, require


# 'check' operates on the proof as supplied. 'produce' recomputes the proof
# from its input prefix. 'mean' checks the standalone Karp optimum.
_GRAPH = (
    ("mean", "positive", "value = w + tail", "value = w - tail"),
    ("mean", "positive", "value > row[i]", "value < row[i]"),
    ("mean", "positive", "last - walks[k][i]", "last + walks[k][i]"),
    ("mean", "positive", "/ (n - k)", "/ (n + k)"),
    ("mean", "positive", "min((last - walks", "max((last - walks"),
    ("mean", "positive", "mean = max(means)", "mean = min(means)"),
    ("mean", "positive", "tail = walks[-1][j]", "tail = walks[-1][i]"),
    ("produce", "dag", "ranks[i] = rank", "ranks[i] = n - rank - 1"),
    ("produce", "dag", "candidate = row[k] + tail", "candidate = row[k] - tail"),
    ("produce", "shortest", "row[j] < candidate", "row[j] > candidate"),
    ("produce", "shortest", "dist[i][j] = w", "dist[i][j] = -w"),
    ("produce", "dag", "dist[i][i] = _ZERO", "dist[i][i] = None"),
    ("produce", "shortest", "else sign * v for v in row", "else v for v in row"),
    ("produce", "negative", "else mean * sign", "else mean"),
    ("produce", "negative", "witness = [sign * p", "witness = [p"),
    ("produce", "period-six", "and mean > 0:", "and mean >= 0:"),
    ("check", "period-six", "if part[i] == part[j]", "if part[i] != part[j]"),
    ("check", "period-six", "lcm(*periods.values())", "gcd(*periods.values())"),
    ("check", "positive", "lengths[i] + 1 - lengths[j]", "lengths[i] - 1 - lengths[j]"),
    ("check", "positive", "lengths[j] = lengths[i] + 1", "lengths[j] = lengths[i] - 1"),
    ("check", "positive", "total += graph[edge]", "total -= graph[edge]"),
    ("check", "positive", "cycle[k - 1], j", "cycle[k], j"),
    ("check", "positive", "mean + potential[i] - w", "mean - potential[i] - w"),
    ("check", "positive", "if not slack:\n            tight.append", "if slack:\n            tight.append"),
    ("check", "shortest", "else -1", "else 1"),
    ("check", "shortest", "row[j] - row[i] - w", "row[j] + row[i] - w"),
    ("check", "dag", "tight[i].append(j)", "tight[j].append(i)"),
    ("check", "dag", "if not slack:\n                    tight", "if slack:\n                    tight"),
    ("check", "dag", "sum(x is not None for x in row)", "sum(x is None for x in row)"),
)


_ASSIGNMENT = (
    ("produce", "unique", "v[j] - matrix[row][j]", "v[j] + matrix[row][j]"),
    ("produce", "unique", "cost < slack[j]", "cost > slack[j]"),
    ("produce", "unique", "delta, col = min", "delta, col = max"),
    ("produce", "unique", "u[start] -= delta", "u[start] += delta"),
    ("produce", "unique", "u[owner[j]] -= delta", "u[owner[j]] += delta"),
    ("produce", "unique", "v[j] += delta", "v[j] -= delta"),
    ("produce", "unique", "slack[j] -= delta", "slack[j] += delta"),
    ("produce", "unique", "(row, j) == banned", "(j, row) == banned"),
    ("produce", "unique", "_hungarian(matrix, (i, j))", "_hungarian(matrix, (i, i))"),
    ("produce", "unique", "sum(u) + sum(v), perm", "sum(u) - sum(v), perm"),
    ("produce", "unique", "if value == best:", "if value < best:"),
    ("produce", "unique", "or value > second", "or value < second"),
    ("produce", "unique", "best - second, *alternative", "second - best, *alternative"),
    ("produce", "unique", "best - second, *alternative", "best - second, *perm"),
    ("produce", "singular", '"TIE", *rival', '"TIE", *perm'),
    ("produce", "unique", '("BAN", value, *rows, *cols)', '("BAN", value, *cols, *rows)'),
    ("check", "unique", "sum(u) + sum(v) == value", "sum(u) - sum(v) == value"),
    ("check", "unique", "bound = u[i] + v[j]", "bound = u[j] + v[i]"),
    ("check", "unique", "bound = u[i] + v[j]", "bound = u[i] - v[j]"),
    ("check", "unique", "if (i, j) == banned:", "if (j, i) == banned:"),
    ("check", "unique", "chosen[i] == j", "chosen[i] != j"),
    ("check", "unique", "second = best - gap", "second = best + gap"),
    ("check", "unique", "banned=(i, j)", "banned=(i, i)"),
    ("check", "unique", "value <= second", "value < second"),
    ("check", "unique", "for i, j in enumerate(perm)) == value",
     "for i, j in enumerate(reversed(perm))) == value"),
)


_NEWTON = (
    ("check", "index-six", "sum(x * y for x", "sum(x + y for x"),
    ("check", "index-six", "sum(x * y for x", "sum(-x * y for x"),
    ("check", "mixed", "tuple(x - y for x", "tuple(x + y for x"),
    ("check", "index-six", "a * d - b * c", "a * c - b * d"),
    ("check", "mixed", "else -term", "else term"),
    ("check", "mixed", "term = row[-1] * _det", "term = row[0] * _det"),
    ("check", "mixed", "t[-1] + _dot", "t[-1] - _dot"),
    ("check", "mixed", "height = max(values)", "height = min(values)"),
    ("check", "coarse", "if value == height", "if value < height"),
    ("check", "index-six", "1 << i for i, value", "1 << (i + 1) for i, value"),
    ("check", "index-six", "if len(rows) < k:", "if len(rows) <= k:"),
    ("check", "mixed", "masks[i] & masks[j]", "masks[i] | masks[j]"),
    ("check", "mixed", "k = len(terms[0]) - 2", "k = len(terms[0]) - 1"),
    ("check", "mixed", "int(t[-1] * scale)", "int(-t[-1] * scale)"),
    ("check", "mixed", "det * _det([*rows", "-det * _det([*rows"),
    ("check", "mixed", "if i not in basis", "if i in basis"),
    ("check", "mixed", "if any(mask & bits", "if all(mask & bits"),
    ("check", "grid", "abs(_det(rows)) if", "_det(rows) if"),
    ("check", "coarse", "if len(rows) == d else 0", "if len(rows) == d else 1"),
    ("produce", "mixed", "terms[basis[0]][-1] - terms[i][-1]", "terms[basis[0]][-1] + terms[i][-1]"),
    ("produce", "coarse", "abs(det) if ties == mask else 0", "abs(det)"),
    ("produce", "grid", "masks = sorted(cells)", "masks = sorted(cells, reverse=True)"),
    ("produce", "mixed", "tokens.extend(edge)", "tokens.extend(reversed(edge))"),
)


_RELU = (
    ("check", "concurrent", "abs(unit[3]) * x", "unit[3] * x"),
    ("check", "concurrent", "f[j] for f in forms", "f[2 - j] for f in forms"),
    ("check", "concurrent", "a / pivot, b / pivot", "b / pivot, a / pivot"),
    ("check", "coincident", "c / pivot)", "-c / pivot)"),
    ("check", "coincident", "jumps.get(line, 0) + w", "jumps.get(line, 0) - w"),
    ("check", "canceled", "w * abs(pivot)", "w * pivot"),
    ("check", "canceled", "jumps.items() if jump", "jumps.items()"),
    ("check", "concurrent", "if value > 0:", "if value < 0:"),
    ("check", "concurrent", "mask |= 1 << i", "mask |= 1 << (i + 1)"),
    ("check", "concurrent", "mask |= 1 << i", "mask &= 1 << i"),
    ("check", "concurrent", "count = 1", "count = 0"),
    ("check", "concurrent", "count += 1 + len(crossings)", "count += len(crossings)"),
    ("check", "concurrent", "count += 1 + len(crossings)", "count += 1 + i"),
    ("check", "concurrent", "if value > 0 or", "if value < 0 or"),
    ("check", "concurrent", "active.append((w * a, w * b", "active.append((w * b, w * a"),
    ("check", "coincident", "active.append((w * a, w * b, w * c))",
     "active.append((w * a, w * b, -w * c))"),
    ("check", "concurrent", "if sign * unit[3] > 0]", "if sign * unit[3] < 0]"),
    ("check", "concurrent", "size = 1 << len(terms)", "size = 2 * len(terms)"),
    ("check", "concurrent", "enumerate(terms) if mask & (1 << i)]\n            require",
     "enumerate(terms) if mask & (1 << (i + 1))]\n            require"),
    ("check", "coincident", "(1 << len(lines)) - 1", "(1 << len(lines)) - 2"),
    ("produce", "coincident", "if sign * unit[3] > 0:", "if sign * unit[3] < 0:"),
    ("produce", "concurrent", "if mask & (1 << i)]\n        tokens", "if not mask & (1 << i)]\n        tokens"),
    ("produce", "concurrent", "line[3] * z", "line[3] + z"),
    ("produce", "canceled", "[background, *active]", "[*active]"),
    ("produce", "coincident", "yield values[0] - 1", "yield values[0] + 1"),
)


def _input(line):
    r = Reader(line)
    kind = r.token()
    if kind == "GRAPH":
        mode = r.token()
        n = r.integer(1, 64)
        edges = [(r.integer(0, n - 1), r.integer(0, n - 1), r.q())
                 for _ in range(r.integer(0, n * n))]
        return "spectral", (n, edges, mode)
    if kind == "ASSIGN":
        n = r.integer(1, 32)
        return "assignment", ([[r.q() for _ in range(n)] for _ in range(n)],)
    if kind == "NEWTON":
        d = r.integer(2, 3)
        return "newton", ([tuple(r.q() for _ in range(d + 1))
                           for _ in range(r.integer(d + 1, 20))],)
    require(kind == "RELU", "unknown proof kind")
    return "relu", ([tuple(r.q() for _ in range(4))
                     for _ in range(r.integer(1, 10))],)


def _rejected(check, arg):
    try:
        check(arg)
    except ValueError as error:
        # Count only a deliberate rejection by the proof checker.
        frame = error.__traceback__
        while frame.tb_next:
            frame = frame.tb_next
        if frame.tb_frame.f_code is not require.__code__:
            raise
        return True
    return False


@lru_cache(maxsize=256)
def _compile(unit):
    return compile(unit, "<mutation>", "exec")


def _killed(text, task, line):
    # Cache code objects for unchanged top-level functions, never their
    # globals. Re-execute every definition in a fresh module dictionary.
    env = {"__package__": "tropical"}
    prelude, *definitions = text.split("\ndef ")
    exec(_compile(prelude), env)
    for definition in definitions:
        exec(_compile("def " + definition), env)
    name, args = _input(line)
    if task == "mean":
        n, edges, mode = args
        require(mode == "max", "mean probe sign")
        expected = Reader(line.split(" MEAN ")[1]).q()
        result = env["_karp"](n, edges)[0]
        return result is not None and result != expected
    if task == "produce":
        proof = encode(env[name](*args))
        return _rejected(verify, proof)
    require(task == "check", "unknown mutation operation")
    record = Reader(line)
    record.token()
    return _rejected(env["verify_" + name], record)


def run(cases):
    """Return the number of distinct mutants killed on certified inputs."""
    root = Path(__file__).resolve().parents[1] / "tropical"
    seen = set()
    controls = set()
    for line in cases.values():
        verify(line)
    for module, faults in (("opt", _GRAPH + _ASSIGNMENT), ("geometry", _NEWTON + _RELU)):
        text = (root / (module + ".py")).read_text()
        for task, name, before, after in faults:
            require(text.count(before) == 1, f"ambiguous site {before}")
            if (name, task) not in controls:
                require(not _killed(text, task, cases[name]), "failed pristine control")
                controls.add((name, task))
            mutant = text.replace(before, after)
            require(mutant != text and mutant not in seen, f"duplicate mutation {before}")
            seen.add(mutant)
            require(_killed(mutant, task, cases[name]), f"survivor {before} -> {after}")
    require(len(seen) == 102, "incomplete source mutation set")
    return len(seen)
