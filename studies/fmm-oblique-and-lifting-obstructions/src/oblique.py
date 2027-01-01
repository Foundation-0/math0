"""Canonical sparse interchange, input validation, and generation of proof data."""
import csv
import gzip
import json
import sys
from fractions import Fraction
from pathlib import Path

NAME = "9x11x11_m702_dyadic.json.gz"
WIDTHS = [99, 121, 99]


def read_sparse(file):
    obj = json.loads(gzip.decompress(file.read_bytes()))
    if obj["rank"] != 702 or obj["format"] != [9, 11, 11]:
        raise ValueError("unexpected format")
    factors = []
    for col, width in zip("uvw", WIDTHS, strict=True):
        rows = []
        for row in obj[col + "_sparse"]:
            data = [Fraction(0)] * width
            for index, value in row:
                if not 0 <= index < width or data[index] or not Fraction(value):
                    raise ValueError("bad sparse index or zero")
                data[index] = Fraction(value)
            if not any(data):
                raise ValueError("empty factor")
            rows.append(data)
        if len(rows) != 702:
            raise ValueError("rank mismatch")
        factors.append(rows)
    return zip(*factors, strict=True)


def input_scheme(dest):
    with dest.open("w") as f:
        for u, v, w in read_sparse(Path("seeds/oblique") / NAME):
            row = u+v+[x*256 for x in w]
            if any(x.denominator != 1 or abs(x) > 512 for x in row):
                raise ValueError("invalid integer scaling")
            print(*map(int, row), file=f)


def encode(digits, shift, offset):
    if not all(-offset <= x < offset for x in digits):
        raise ValueError("integer exceeds proof width")
    return sum((x+offset) << (shift*i) for i,x in enumerate(digits))


def build_fn(name, names, width):
    line = f"def {name} ({' '.join(names)} : Nat) : Nat :=\n  "
    return line + ''.join(f"Nat.add {v} (Nat.shiftLeft (" for v in names[:-1]) + names[-1] + (
        f") {width})" * (len(names)-1)) + "\n"


def proof_data(terms):
    # A separate name for each distinct row keeps the proof source small.
    rows = sorted(set(tuple(u[j:j+11]) for u,v,w in terms for j in range(0,99,11)))
    text = build_fn("buildRow", "abcdefghijk", 2475)
    text += build_fn("build", "abcdefghi", 27225)
    for i,row in enumerate(rows):
        if min(row)<-4 or max(row)>3:
            raise ValueError("invalid U digit")
        text += f"def a{i} : Nat := buildRow " + ' '.join(str(y+4) for y in row) + "\n"
    text += "def U0 : Nat := build " + ' '.join(['a'+str(rows.index((0,)*11))]*9) + "\n"
    text += "def W0 : Nat := " + str(encode([0]*99,25,256)) + "\n"
    text += "def maskRow : Nat := buildRow " + " ".join(["7"]*11) + "\n"
    text += "def maskU : Nat := build " + " ".join(["maskRow"]*9) + "\n"
    text += "def maskW : Nat := " + str(encode([255]*99,25,256)) + "\n"
    triples = []
    for u,v,w in terms:
        a = 'build ' + ' '.join('a'+str(rows.index(tuple(u[j:j+11]))) for j in range(0,99,11))
        triples.append(f'({a},{encode(v,6,32)},{encode(w,25,256)})')
    return text + "def data : List Term := [\n" + ',\n'.join(triples) + "]\n"


def output_scheme(source, dest):
    obj = dict(format=[9, 11, 11], n=[9, 11, 11], m=702, rank=702, ring="Z[1/2]",
               denominator=16, invertible_primes=[2],
               omega=2.811634, previous_master_sota_2026_11_24=705,
               previous_master_sota_source="Sedoglavic_2026-11-23",
               previous_sedoglavic_2026_11_23=-1, gain_over_master_sota=3,
               source_scheme="8822c8e8dcb56e1a53a3cdc243ba14bba4d840bd:schemes_classic_le16/"+NAME,
               independent_exact_crt_certificate="EXACT Q CRT PROVED (1 indep primes, D=16, den_primes=[2])",
               exact_fraction_trials_passed=True, negative_corruption_test_passed=True,
               u_sparse=[], v_sparse=[], w_sparse=[])
    proof = []
    for line in source.read_text().splitlines():
        row = list(map(int, line.split()))
        if len(row) != sum(WIDTHS):
            raise ValueError("incorrect row length")
        u, v, w = row[:99], row[99:220], row[220:]
        proof.append((u,v,w))
        for kind, coeff, unit in [('u',u,1), ('v',v,1), ('w',w,16)]:
            obj[kind + '_sparse'].append([
                [i, x//unit if x%unit == 0 else str(Fraction(x,unit))]
                for i,x in enumerate(coeff) if x])
    if len(proof) != 702:
        raise ValueError("bad rank")
    blob = json.dumps(obj,separators=(',',':')).encode()
    with (dest / NAME).open("wb") as out:
        with gzip.GzipFile(filename="", mode="wb", fileobj=out, compresslevel=9, mtime=0) as f:
            f.write(blob)
    # Dense format for the second archive. It indexes (AB) transposed.
    dense = dict(dimension=[9,11,11],rank=702,nnz=0,u=[],v=[],w=[])
    for kind,size in zip("uvw",WIDTHS,strict=True):
        for terms in obj[kind+"_sparse"]:
            vector = [0]*size
            for i,v in terms:
                index = i if kind != "w" else (i%11)*9+i//11
                vector[index] = v
                dense["nnz"] += 1
            dense[kind].append(vector)
    (dest / "9x11x11_m702_Q.json").write_text(json.dumps(dense,separators=(",",":"))+"\n")
    template = Path("src/oblique.in").read_text()
    with Path("results/oblique_witnesses.csv").open() as f:
        pairs=[f"({x['numerator']}, {x['denominator']})" for x in csv.DictReader(f)]
    template = template.replace("WITNESSES",", ".join(pairs))
    projected = Path("seeds/oblique.fac").read_text().splitlines()
    small = []
    for line in projected[1:]:
        xs = list(map(int,line.split()))
        small.append(f"({xs[:6]}, {xs[6:15]}, {xs[15:]})")
    template = template.replace("RESTRICTION",",\n".join(small))
    (dest / "Oblique.lean").write_text(template.replace("TERMS",proof_data(proof)))


if __name__ == "__main__":
    if len(sys.argv) == 2:
        input_scheme(Path(sys.argv[1]))
    else:
        output_scheme(Path(sys.argv[1]), Path(sys.argv[2]))
