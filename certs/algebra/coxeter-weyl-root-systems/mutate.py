"""Corrupt the certificates in memory and exercise individual rejection paths."""

from copy import deepcopy
from hashlib import sha256
from pathlib import Path
import runpy
from tempfile import TemporaryDirectory
from types import SimpleNamespace

v = SimpleNamespace(**runpy.run_path(str(Path(__file__).with_name("verify.py"))))


def reject(expected, function, *args):
    try:
        function(*args)
    except v.Invalid as exc:
        if str(exc) != expected:
            raise RuntimeError(f"expected {expected!r}, saw {exc!r}") from exc
    else:
        raise RuntimeError(f"accepted corruption of {expected}")
    return 1


def files():
    count = 0
    for bad, message in (
        (b'{"type":\n', "malformed JSON"),
        (b'{"type":"A1","type":"A1"}\n', "noncanonical JSON"),
        (b'{"type":"A1"}\r\n', "noncanonical JSON"),
        (b'{"det":true,"type":"A1"}\n', "invalid integer field"),
        (b'{"det":2.0,"type":"A1"}\n', "invalid integer field"),
        (b'{"roots":[1,2],"type":"A1"}\n', "invalid integer field"),
    ):
        count += reject(message, v.read_table, bad)
    with TemporaryDirectory() as tmp:
        folder = Path(tmp) / "data"
        folder.mkdir()
        manifest = folder.parent / "SHA256SUMS"
        manifest.write_bytes((v.DATA.parent / "SHA256SUMS").read_bytes())
        for source in v.DATA.iterdir():
            (folder / source.name).write_bytes(source.read_bytes())
        v.load(folder)
        path = folder / "systems.jsonl"
        original = path.read_bytes()
        forged = original.replace(b'"det":2', b'"det":3', 1)
        path.write_bytes(forged)
        count += reject("SHA256SUMS", v.load, folder)
        # Even a matching replacement hash must not certify the wrong determinant.
        manifest.write_text(manifest.read_text(encoding="ascii").replace(
            sha256(original).hexdigest(), sha256(forged).hexdigest()), encoding="ascii")
        count += reject("A1 failed Cartan determinant", v.verify, folder)
        path.write_bytes(forged.split(b'\n', 1)[1])
        manifest.write_text(manifest.read_text(encoding="ascii").replace(
            sha256(forged).hexdigest(), sha256(path.read_bytes()).hexdigest()), encoding="ascii")
        count += reject("type inventory", v.load, folder)
        path.unlink()
        count += reject("file inventory", v.load, folder)
    return count


def pair_faults():
    count = 0
    # Bypass the model and checksum gates. Each example violates a specific axiom.
    for roots, message in (
        ([(1,)], "nonzero and opposite"),
        ([(1,), (-1,), (2,), (-2,)], "reducedness"),
        ([(2, 0), (-2, 0), (1, 2), (-1, -2)], "crystallographic pairing"),
        ([(1, 0), (-1, 0), (0, 2), (0, -2)], "squared-length ratio"),
        ([(1, -1, 0), (-1, 1, 0), (0, 1, -1), (0, -1, 1)], "reflection closure"),
    ):
        count += reject(message, v.check_pairs, "test", roots, [], {})
    return count


def finite_faults(rows, angles):
    count = 0
    by_type = {r["type"]: (r, h) for r, h in zip(rows, angles)}
    for name, field, value, message in (
        ("A1", "roots", [[2, -2]], "cardinality"),
        ("A1", "roots", [[2, -2], [2, -2]], "duplicate or unordered roots"),
        ("A2", "simple", [[-2, 2, 0], [0, 2, -2]], "Cartan pairing"),
        ("B3", "cartan", by_type["C3"][0]["cartan"], "Dynkin diagram"),
        ("D4", "det", 2, "Cartan determinant"),
        ("D4", "degrees", [2, 3, 5, 6], "group order"),
        # Identical order, sum and largest degree. Only the polynomial exposes this.
        ("E6", "degrees", [2, 6, 6, 6, 10, 12], "fundamental degrees"),
        ("F4", "order", 576, "group order"),
        ("B2", "h", 2, "expected order of c"),
        ("A2", "coxeter", [[-1, 1], [-1, 0]], "Coxeter matrix"),
        ("A2", "longest", [1, 2], "longest length"),
        ("A2", "longest", [1, 0, 1], "reflection index"),
        ("A2", "longest", [1, 1, 2], "longest inversion set"),
    ):
        row, h = by_type[name]
        count += reject(message, v.check_system, {**row, field: value}, h)
    row, h = by_type["G2"]
    for field in ("products", "ratios"):
        fake = deepcopy(h)
        fake[field][0] += 1
        fake[field][-1] -= 1
        count += reject("angle histogram", v.check_system, row, fake)

    row, h = by_type["E8"]
    corrupted = deepcopy(row)
    root = next(x for x in corrupted["roots"] if 0 not in x)
    root[0] *= -1
    corrupted["roots"].sort()
    count += reject("ambient model", v.check_system, corrupted, h)
    return count


def extension_faults(row, h, extensions):
    coords = v.check_system(row, h)
    count = 0
    for i, field, value, message in (
        (0, "marks", [1, 3, 2, 4, 5, 6, 4, 2, 3], "affine marks"),
        (0, "det", 1, "affine determinant"),
        (0, "signature", [9, 0, 0], "affine inertia"),
        (1, "det", 1, "hyperbolic determinant"),
        (1, "signature", [8, 2, 0], "Lorentzian inertia"),
    ):
        fake = deepcopy(extensions)
        fake[i][field] = value
        count += reject(message, v.check_extensions, fake, coords)
    for i, message in enumerate(("affine diagram", "overextension")):
        fake = deepcopy(extensions)
        a = fake[i]["cartan"]
        a[0][1] = a[1][0] = 0
        count += reject(message, v.check_extensions, fake, coords)
    return count


def main():
    rows, angles, extensions, fivefold = v.load(v.DATA)
    count = files() + pair_faults() + finite_faults(rows, angles)
    count += extension_faults(rows[-1], angles[-1], extensions)
    fake = deepcopy(fivefold)
    fake[0]["products"][0] = [3, 0]
    count += reject("pentagonal products", v.check_fivefold, fake)
    fake = deepcopy(fivefold)
    fake[1]["traces"] = fake[0]["traces"]
    count += reject("rotation traces", v.check_fivefold, fake)
    print(f"PASS Python rejected {count}/{count} corruptions at the intended checks")


if __name__ == "__main__":
    main()
