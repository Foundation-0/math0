"""Require every distinct adversarial record to fail individual verification."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from certify import decode, encode, read_catalog, verify_line


def _semantic(record):
    """Keep the schema and scalar types intact while corrupting the evidence."""
    kind = record["kind"]
    for key in ("order", "row_pluses", "determinant", "gram_determinant", "prime",
                "squarefree_part", "valuation", "lambda_t", "t"):
        if key in record:
            yield {key: record[key] + 1}
    for i in range(len(record.get("parameters", []))):
        params = record["parameters"].copy()
        params[i] += 1
        yield {"parameters": params}

    if "matrix" in record:
        n = len(record["matrix"])
        for i in range(n):
            matrix = [row.copy() for row in record["matrix"]]
            j = (i + 1) % n
            if kind == "srg":
                matrix[i][j] ^= 1
                matrix[j][i] ^= 1
            else:
                matrix[i][j] *= -1
                if kind == "conference":
                    # Retain symmetry or skew symmetry and zero diagonal.
                    matrix[j][i] *= -1
            yield {"matrix": matrix}

    if kind == "hadamard":
        # A row sign change preserves orthogonality. Correct the determinant
        # too, so only the claimed construction distinguishes this forgery.
        first, *rest = record["matrix"]
        yield {"matrix": [[-x for x in first], *rest], "determinant": -record["determinant"]}
    elif kind == "divisibility":
        yield {"required_overlap": str(record["order"] // 4)}
    elif kind == "design":
        # Move one incidence. All blocks remain sorted, distinct k-subsets.
        v = record["parameters"][0]
        for i in range(v):
            blocks = record["blocks"].copy()
            j = (i + 1) % v
            b = next(b for b in blocks if i in b and j not in b)
            blocks.remove(b)
            replacement = sorted((set(b) - {i}) | {j})
            if replacement in blocks:
                raise RuntimeError("corruption produced a duplicate block")
            yield {"blocks": sorted([*blocks, replacement])}
    elif kind == "brc":
        yield {"residues": [*record["residues"][:-1], record["prime"] - 1]}
    elif kind == "srg_obstruction":
        yield {"failure": "krein" if record["failure"] == "multiplicity" else "multiplicity"}
    elif kind == "nonisomorphic":
        yield {"right": record["left"]}
        for side in ("left_cycles", "right_cycles"):
            for i in range(len(record[side])):
                cycles = [row.copy() for row in record[side]]
                cycles[i][0] += 1
                yield {side: cycles}

    if "spectrum" in record:
        for i in range(len(record["spectrum"])):
            spectrum = [row.copy() for row in record["spectrum"]]
            m = spectrum[i][1]
            spectrum[i][1] = m + 1 if type(m) is int else m.split("/")[0]
            yield {"spectrum": spectrum}
    for i in range(len(record.get("krein", []))):
        q = record["krein"].copy()
        q[i] = "1"
        yield {"krein": q}


def _invalid_shapes(record):
    line = encode(record)
    # A parser that silently accepts the last occurrence would see a valid file.
    yield '{"\\u006eame":"ambiguous",' + line[1:]
    yield line[:-1]
    yield encode(record | {"unexpected": 0})
    yield encode(record | {"name": False})
    yield encode({k: v for k, v in record.items() if k != "kind"})
    for key in ("matrix", "blocks", "spectrum", "parameters", "residues"):
        if key in record:
            yield encode(record | {key: record[key][:-1]})


def _parser_cases(record):
    line = encode(record)
    yield line + line
    yield line.ljust(65537)
    yield "[]"
    yield encode(record | {"order": 1 << 256})
    yield encode(record | {"order": 4.0})
    yield encode(record | {"order": None})
    for literal in ("NaN", "Infinity", "-Infinity", "4e0", "[" * 16 + "4" + "]" * 16):
        yield line.replace('"order":4', '"order":' + literal)


def main():
    catalog = read_catalog()
    seen = set()

    def reject(line, source):
        if line in seen:
            raise RuntimeError(f"duplicate corruption for {source}")
        seen.add(line)
        try:
            verify_line(line)
        except ValueError:
            return
        raise RuntimeError(f"accepted corruption {len(seen)} for {source}")

    for record in catalog:
        for change in _semantic(record):
            line = encode(record | change)
            decode(line)  # The semantic cases must pass the strict JSON parser.
            reject(line, record["name"])
    semantic = len(seen)
    for record in catalog:
        for line in _invalid_shapes(record):
            reject(line, record["name"])
    for line in _parser_cases(catalog[0]):
        reject(line, "parser")
    if len(seen) < 500 or semantic * 2 < len(seen):
        raise RuntimeError("insufficient adversarial coverage")
    print(f"corruptions rejected {len(seen)}/{len(seen)} "
          f"({semantic} semantic, {len(seen) - semantic} structural or malformed)")


if __name__ == "__main__":
    main()
