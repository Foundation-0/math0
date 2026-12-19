"""Generate or check canonical records, then export bounded integer fixtures."""

import argparse
from collections import Counter
from copy import deepcopy
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parent
DATA = ROOT / "data"
MANIFEST = ROOT / "SHA256SUMS"


def load(name):
    # Isolated mode omits the script directory. Load only named sibling files.
    spec = spec_from_file_location(name, ROOT / f"{name}.py")
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


planar = load("planar")
spatial = load("spatial")
cones = load("cones")
obstructions = load("obstructions")


def require(test, message):
    if not test:
        raise ValueError(message)


def initializer(value):
    if type(value) is int:
        return str(value)
    return "{" + ",".join(map(initializer, value)) + "}"


def fixtures(polygons, solids):
    lines = ["static const Pick picks[] = {"]
    for p in polygons:
        for t, (_, inside) in enumerate(p["counts"], 1):
            lines.append(initializer([p["area2"]*t*t, inside, p["boundary"]*t]) + ",")
    lines.extend(["};", "static const Solid solids[] = {"])
    for p in solids:
        axes = list(zip(*p["vertices"]))
        planes = p["planes"]
        require(4 <= len(planes) <= 16, "native plane capacity")
        for t, (total, inside) in enumerate(p["counts"], 1):
            lo = [t*min(a) for a in axes]
            hi = [t*max(a) for a in axes]
            lines.append(initializer([lo, hi, planes, len(planes), t,
                                      total, inside, p["c6"], p["h"]]) + ",")
    lines.append("};")
    return "\n".join(lines) + "\n"


def check_scope(polygons, solids):
    for rows in (polygons, solids):
        require(len({r["name"] for r in rows}) == len(rows), "duplicate name")
    grid = [p for p in polygons if p["name"].startswith("grid-")]
    require(Counter(len(p["vertices"]) for p in grid) ==
            dict(enumerate((13, 25, 35, 40, 24, 9, 1), 3)), "grid coverage")
    require(len(polygons) == 155 and len(solids) == 24, "suite coverage")
    reeve = [p for p in solids if p["name"].startswith("reeve-")]
    heights = list(range(1, 14)) + [20]
    require([p["vertices"][3][2] for p in reeve] == heights, "Reeve heights")
    require({tuple(p["counts"][0]) for p in reeve} == {(4, 0)}, "Reeve counts")
    require(len({tuple(p["volume"]) for p in reeve}) == len(heights), "volume collision")


def encode(rows):
    return b"".join((json.dumps(row, sort_keys=True, separators=(",", ":"),
                                allow_nan=False) + "\n").encode("ascii") for row in rows)


def manifest(files):
    return "".join(f"{sha256(payload).hexdigest()}  data/{name}\n"
                   for name, payload in sorted(files.items())).encode("ascii")


def validate_files(actual, sums, expected):
    require(actual.keys() == expected.keys(), "JSONL file set")
    require(manifest(actual) == sums, "SHA256SUMS mismatch")
    for name in actual:
        require(actual[name] == expected[name], f"regeneration mismatch in {name}")


def reject(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return 1
    raise ValueError(f"{fn.__name__} accepted a fault")


def fault_tests(polygons, solids, files):
    n = planar.mutations() + spatial.mutations()
    # Move both counts together. A boundary-only test would miss the change.
    for rows, inspect in ((polygons, cones.planar_counts), (solids, cones.half_open)):
        for i, row in enumerate(rows):
            bad = deepcopy(row)
            counts = bad["counts"]
            j = i % len(counts)
            counts[j] = [x + 1 for x in counts[j]]
            n += reject(inspect, bad)
    cube = next(p for p in solids if p["name"] == "cube")
    for key in ("tetrahedra", "planes", "counts", "h", "c6", "volume"):
        bad = deepcopy(cube)
        if key in ("tetrahedra", "planes"):
            bad[key].pop()
        elif key == "counts":
            bad[key][-1][1] += 1
        else:
            bad[key][0] += 1
        n += reject(cones.half_open, bad)
    n += reject(cones.half_open, {**cube, "counts": cube["counts"][:-1]})
    n += reject(cones.half_open, {**cube, "volume": [0, 0]})
    overlap = deepcopy(cube)
    overlap["tetrahedra"].append([0, 1, 2, 4])
    n += reject(cones.half_open, overlap)

    sums = manifest(files)
    n += reject(validate_files, files, sums[:-1], files)
    for name in files:
        truncated = {**files, name: files[name][:-1]}
        n += reject(validate_files, truncated, sums, files)
        n += reject(validate_files, truncated, manifest(truncated), files)
        missing = files.copy()
        del missing[name]
        n += reject(validate_files, missing, manifest(missing), files)
    return n


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--generate", action="store_true", help="replace data and checksums")
    parser.add_argument("--header", action="store_true", help="write build/fixtures.h")
    args = parser.parse_args()

    polygons = list(planar.records())
    solids = list(spatial.records())
    check_scope(polygons, solids)
    for row in polygons:
        planar.verify(row)
        cones.planar_counts(row)
    proof = [cones.half_open(row) for row in solids]
    witnesses = [planar.bowtie(), obstructions.period_two(), obstructions.even_part(),
                 obstructions.drift(20, 1000), obstructions.drift(13, 10000)]
    files = {"polygons.jsonl": encode(polygons), "solids.jsonl": encode(solids),
             "cones.jsonl": encode(proof), "obstructions.jsonl": encode(witnesses)}
    killed = fault_tests(polygons, solids, files)

    if args.generate:
        DATA.mkdir(exist_ok=True)
        for name, payload in files.items():
            (DATA / name).write_bytes(payload)
        MANIFEST.write_bytes(manifest(files))
    actual = {p.name: p.read_bytes() for p in DATA.glob("*.jsonl")}
    validate_files(actual, MANIFEST.read_bytes(), files)
    if args.header:
        build = ROOT / "build"
        build.mkdir(exist_ok=True)
        (build / "fixtures.h").write_text(fixtures(polygons, solids), encoding="ascii")

    print(f"polygons={len(polygons)} dilations={8*len(polygons)} "
          f"unit_triangles={sum(len(p['triangles']) for p in polygons)}")
    print(f"solids={len(solids)} dilations={7*len(solids)} "
          f"tetrahedra={sum(len(c['indices']) for c in proof)} "
          f"cone_residues={sum(sum(c['indices']) for c in proof)}")
    print(f"witnesses={len(witnesses)} mutations_rejected={killed} "
          f"files={len(files)} identity_discrepancies=0 PASS")


if __name__ == "__main__":
    main()
