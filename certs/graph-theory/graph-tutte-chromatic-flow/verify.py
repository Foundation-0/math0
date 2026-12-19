"""Reconstruct, verify and optionally export the finite certificates."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "src"))

import drift
import mutations
import native_input
import small
from algebra import Invalid, require
from certificates import certify_duals, certify_graph, certify_snark, check_equivalent
from graphs import catalogue


def encode(records):
    return b"".join((json.dumps(r, sort_keys=True, separators=(",", ":"), allow_nan=False)
                     + "\n").encode("ascii") for r in records)


def dataset(files, write):
    """Compare canonical bytes, including names, field types, order and row count."""
    directory = ROOT / "data"
    manifest = ROOT / "SHA256SUMS"
    if write:
        directory.mkdir(exist_ok=True)
    hashes = []
    for name, records in sorted(files.items()):
        payload = encode(records)
        path = directory / name
        if write:
            path.write_bytes(payload)
        require(path.read_bytes() == payload, f"certificate mismatch in {name}")
        hashes.append(f"{sha256(payload).hexdigest()}  data/{name}\n")
    require({f.name for f in directory.iterdir()} == files.keys(), "unexpected data files")
    checksums = "".join(hashes).encode("ascii")
    if write:
        manifest.write_bytes(checksums)
    require(manifest.read_bytes() == checksums, "manifest mismatch")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="replace data and manifest")
    parser.add_argument("--export", type=Path, help="write the native test stream")
    parser.add_argument("--test-binary", type=Path, help="inject corruptions into the native input")
    args = parser.parse_args()
    if args.test_binary and not args.export:
        parser.error("--test-binary requires --export")

    graphs = catalogue()
    rows = {name: certify_graph(name, graph) for name, graph in graphs.items()}
    pairs = certify_duals(graphs, rows)
    equivalences = [
        check_equivalent(graphs, rows, ("path6", "star6", "fork6"), False),
        check_equivalent(graphs, rows, ("straight", "twisted"), True),
    ]
    snark, vectors = certify_snark(graphs, rows)
    rounding = drift.examples(rows["Petersen"])
    small_graphs = small.run()
    killed = mutations.run(graphs, rows, pairs, snark, vectors)
    dataset({
        "graphs.jsonl": rows.values(),
        "duals.jsonl": pairs,
        "equivalent.jsonl": equivalences,
        "petersen.jsonl": [snark],
        "flows5.jsonl": vectors,
        "binary64.jsonl": rounding,
    }, args.write)

    print(f"graphs={len(rows)} terms={sum(len(r['terms']) for r in rows.values())} "
          f"orders={sum(r['orders'] for r in rows.values())} duals={len(pairs)} "
          "coefficient_residual=0")
    print(f"evaluations={5*len(rows)} colour_counts={5*len(rows)} flow_counts={5*len(rows)} "
          f"discrepancies=0 small_multigraphs={small_graphs} mutations={killed}")
    print(f"Petersen flows(2..5)=0,0,0,{len(vectors)} edge_colourings(3)=0 "
          f"binary64_failures={len(rounding)}")
    if args.export:
        native_input.export(args.export, rows, pairs, vectors)
    if args.test_binary:
        count = native_input.corruption_tests(args.test_binary.resolve(), args.export)
        print(f"native stream corruptions rejected={count}")
    print("PASS")


if __name__ == "__main__":
    try:
        main()
    except (Invalid, OSError) as exc:
        sys.exit(f"verification failed: {exc}")
