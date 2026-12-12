"""Regenerate and verify the complete corpus using only the standard library."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

import checker
from checker import require
from graphs import Graph, catalogue
import mutations
import oracle
import rounding
import small


def rounding_graph(record):
    edges = [(u, v) for u, v, multiplicity in record["edges"] for _ in range(multiplicity)]
    return Graph("grounded", record["n"], edges)


def generate(graphs):
    def collect(generator):
        return [row for graph in graphs.values() for row in generator(graph)]

    elimination = rounding.generate()
    reducer = oracle.Reducer(rounding_graph(elimination), elimination["q"])
    f, d, times = reducer.reduce(elimination["divisor"])
    return {
        "graphs": [g.record() for g in graphs.values()],
        "classes": collect(oracle.classes),
        "ranks": collect(oracle.pairs),
        "orientations": collect(oracle.obstructions),
        "greedy": [oracle.greedy(graphs["double"])],
        "rounding": [dict(elimination=elimination, script=f, reduced=d, waves=times)],
    }


def encode(rows):
    return b"".join((json.dumps(row, separators=(",", ":"), sort_keys=True, allow_nan=False)
                     + "\n").encode("ascii") for row in rows)


def no_real(literal):
    raise ValueError(f"non-integer literal {literal}")


def decode(payload):
    rows = [json.loads(line, parse_float=no_real, parse_constant=no_real)
            for line in payload.splitlines()]
    checker.exact_fields(rows)
    require(encode(rows) == payload, "non-canonical JSON")
    return rows


def corpus(graphs, write):
    """Require byte identity of all files and of the manifest itself."""
    generated = generate(graphs)
    files = {name + ".jsonl": encode(rows) for name, rows in generated.items()}
    files["native.txt"] = oracle.native_stream(graphs, generated["classes"], generated["orientations"])
    directory = ROOT / "certificates"
    manifest = ROOT / "SHA256SUMS"
    hashes = "".join(f"{sha256(blob).hexdigest()}  certificates/{name}\n"
                     for name, blob in sorted(files.items())).encode("ascii")
    if write:
        directory.mkdir(exist_ok=True)
        for name, payload in files.items():
            (directory / name).write_bytes(payload)
        manifest.write_bytes(hashes)
    require({p.name for p in directory.iterdir()} == files.keys(), "unexpected certificate inventory")
    require(manifest.read_bytes() == hashes, "manifest differs from regeneration")
    for name, payload in files.items():
        require((directory / name).read_bytes() == payload, f"regeneration differs for {name}")
    return ({key: decode((directory / (key + ".jsonl")).read_bytes()) for key in generated},
            (directory / "native.txt").read_bytes())


def verify_stream(graphs, stream):
    """Replay all native inputs and re-reduce signed translates from scratch."""
    catalogue = {(g.n, g.edges): g for g in graphs.values()}
    reducers = {}
    count, *rows = stream.splitlines()
    require(len(rows) == int(count), "native row count")
    reduced = 0
    for line in rows:
        n, m, q, *fields = map(int, line.split())
        edges = tuple(zip(fields[:2*m:2], fields[1:2*m:2]))
        graph = catalogue[n, edges]
        require(len(fields) == 2*m + 4*n, "invalid native row")
        d, f, result, waves = [fields[i:i+n] for i in range(2*m, len(fields), n)]
        require(checker.fire(graph, d, f) == result, "native firing mismatch")
        require(checker.waves(graph, q, result) == waves, "native burn mismatch")
        if -1 not in waves:
            key = (graph.name, q)
            if key not in reducers:
                reducers[key] = oracle.Reducer(graph, q)
            normal = [x - f[q] for x in f]
            require(reducers[key].reduce(d) == (normal, result, waves), "non-unique reduction")
            reduced += 1
    return len(rows), reduced


def verify(graphs, data):
    require([g["name"] for g in data["graphs"]] == list(graphs), "graph inventory")
    for row in data["graphs"]:
        checker.graph_data(graphs[row["name"]], row)
    losing = 0
    for name, graph in graphs.items():
        rows = [r for r in data["classes"] if r["graph"] == name]
        losing += checker.classes(graph, rows)
        orders = [r for r in data["orientations"] if r["graph"] == name]
        require([r["order"][0] for r in orders] == list(graph.vertices), "missing source")
        for row in orders:
            checker.obstruction(graph, row)
        roots = {r["q"] for r in data["ranks"] if r["graph"] == name}
        require(roots == set(graph.vertices), "missing rank root")
    cases = {(row["graph"], tuple(row["left"]["divisor"])) for row in data["ranks"]}
    require(len(cases) == len(data["ranks"]) == 271, "rank pair inventory")
    special = sum(checker.pair(graphs[row["graph"]], row) for row in data["ranks"])
    checker.cycle(graphs["double"], data["greedy"][0])
    case = data["rounding"][0]
    checker.precision(rounding_graph(case["elimination"]), case)
    return losing, special


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="replace the corpus and manifest")
    graphs = catalogue()
    data, stream = corpus(graphs, parser.parse_args().write)
    losing, special = verify(graphs, data)
    size, reduced = verify_stream(graphs, stream)
    small_graphs, shifts, lattice = small.run()
    killed, attempted = mutations.run(graphs, data)
    pairs = len(data["ranks"])
    wins = sum(len(row[side]["wins"]) for row in data["ranks"] for side in ("left", "right"))
    print(f"graphs={len(graphs)} classes_per_degree={len(data['classes'])} "
          f"losing_at_g_minus_one={losing} losing_at_g=0 orientations={len(data['orientations'])}")
    print(f"Riemann-Roch={pairs} ranks={2*pairs} lower_scripts={wins} blockers={2*pairs} "
          f"Clifford_pairs={special}")
    print(f"greedy_period=2 binary32_debt=1 native_cases={size} full_burns={reduced}")
    print(f"small_graphs={small_graphs} signed_reductions={shifts} lattice_ranks={lattice}")
    print(f"Python certificate mutations killed={killed}/{attempted} (100%)")
    print("PASS")


if __name__ == "__main__":
    try:
        main()
    except (ArithmeticError, OSError, ValueError) as exc:
        sys.exit(f"verification failed: {exc}")
