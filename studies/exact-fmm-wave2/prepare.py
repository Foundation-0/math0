"""Optional re-extraction of the normalized numerical seed data from pinned files."""

from fractions import Fraction as Rat
from pathlib import Path
import hashlib, gzip, io, json, re, struct, subprocess, sys, zipfile

DATA = Path(__file__).resolve().parent / "data"


def decode(key, url, raw):
    a, b, c = map(int, key[:-1].split("x") if "x" in key else key[:3])
    if key == "444F":
        with zipfile.ZipFile(io.BytesIO(raw)) as z:
            v = struct.unpack("<2256q", z.read("4,4,4.npy")[128:])
        return [
            [[v[(m * 16 + i) * 47 + r] for i in range(16)] for m in range(3)]
            for r in range(47)
        ]
    src = raw.decode()
    if key == "455F":
        return [
            [sum(m, []) for m in t]
            for t in json.loads(src.replace("{", "[").replace("}", "]"))
        ]
    if url.endswith(".exp"):
        return [
            [
                [
                    int(f"{l}{i}{j}" in line)
                    for i in range(1, x + 1)
                    for j in range(1, y + 1)
                ]
                for l, x, y in zip("abc", (a, b, c), (b, c, a))
            ]
            for line in src.splitlines()
        ]
    if url.endswith(".mpl"):
        return [
            [
                [Rat(x) for x in re.findall("[-0-9/]+", mat)]
                for mat in re.findall(r"Matrix\(\d+, \d+, (\[.*?\])\)", t)
            ]
            for t in src.split("Triad([")[1:]
        ]
    obj = json.loads(src, parse_float=Rat)
    if "u_fresh" not in obj:
        return list(zip(*(obj[k] for k in "uvw")))

    def forms(k, n):
        basis = [[int(i == j) for j in range(n)] for i in range(n)]

        def expand(h):
            return [sum(w["value"] * basis[w["index"]][i] for w in h) for i in range(n)]

        for h in obj[k + "_fresh"]:
            basis.append(expand(h))
        return [expand(h) for h in obj[k]]

    return list(zip(forms("u", a * b), forms("v", b * c), zip(*forms("w", obj["m"]))))


def value(x):
    x = Rat(x)
    return x.numerator if x.denominator == 1 else str(x)


def main():
    result = {}
    for key, pin in json.loads((DATA / "inputs.json").read_text()).items():
        src = (
            (Path(sys.argv[1]) / key).read_bytes()
            if len(sys.argv) > 1
            else subprocess.check_output(["curl", "-fsSL", "--retry", "3", pin["url"]])
        )
        if hashlib.sha256(src).hexdigest() != pin["sha256"]:
            raise ValueError(key)
        t = decode(key, pin["url"], src)
        result[key] = [[list(map(value, v)) for v in tri] for tri in t]
    b = (json.dumps(result, sort_keys=True, separators=(",", ":")) + "\n").encode()
    (DATA / "blocks.json.gz").write_bytes(gzip.compress(b, compresslevel=9, mtime=0))


if __name__ == "__main__":
    main()
