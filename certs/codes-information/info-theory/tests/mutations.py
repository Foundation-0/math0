"""Deterministic rejection tests and single-site predicate removals.

A source mutant must still accept the original suite and must accept its
own invalid witness. Compile errors, crashes and sanitizer reports fail the
audit. They never count as kills.
"""
from fractions import Fraction as F
from hashlib import sha256
from io import BytesIO
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "python"))
from verify import verify

BASE = Path("data/certificates.itc").read_bytes()
ROWS = {key: row.split()[2:] for row in BASE.decode("ascii").splitlines()[1:]
        for key in [" ".join(row.split()[:2])]}


def case(key, changes=None, *, payload=None):
    body = ROWS[key].copy() if payload is None else list(map(str, payload))
    for i, x in (changes or {}).items():
        body[i] = str(x)
    return ("ITC1 1\n" + " ".join([key, *body]) + "\n").encode("ascii")


def indefinite():
    # A rank-four slack with exact LDL residual zero but a negative pivot.
    t = F(559017, 250000)
    gram = [int(i == j or max(i, j) == 1) for i in range(5) for j in range(5)]
    diag = [t-1, 0, *(t*(t-i)/(t-i+1) for i in (2, 3, 4))]
    a, b, c = [1/(i-t) for i in (1, 2, 3)]
    lower = [1, a, 0, a, 0, b, a, 0, b, c]
    return case("theta c5outer", payload=[u for x in (t, *gram, *diag, *lower) for u in (x, 0)])


def predicates():
    # name, negative example, module, Python substitution, C substitution
    yield ("unreduced", case("dmc bec", {0: "2/2"}), "verify",
           ("if str(x).encode(\"ascii\") != token:", "if False:"),
           ("(n || !minus) && gcdq(n,d)==1", "n || !minus"))
    row = case("dmc bec").split(b"\n", 1)[1]
    yield ("duplicate", b"ITC1 2\n" + row + row, "verify",
           ("(kind, name) <= previous", "(kind, name) < previous"),
           ("strcmp(name,prev_name)>0", "strcmp(name,prev_name)>=0"))
    yield ("small_violation", case("shannon tiny_submod", {1: 0}), "cones",
           ('_check(not negatives, "outside Shannon cone")', 'pass'),
           ("CHECK(s.n >= 0);", "CHECK(true);"))
    # The signed rows sum to the zero functional.
    yield ("negative_dual", case("farkas chain3", {15: 1, 16: -1, 17: -1, 18: 1}), "cones",
           ('_check(all(w >= 0 for w in weights), "negative conic weight")', 'pass'),
           ("CHECK(weights[t].n >= 0);", "CHECK(true);"))
    yield ("copy_residual", case("zy copy_a_over_cd", {100: 2}), "cones",
           ("value == coefficient", "True"),
           ("CHECK(eq(sum[i], target[i]));", "CHECK(true);"))
    # Complementing A preserves every entropy but changes its truth table.
    yield ("truth_table", case("nonlinear and_or", {0: 1, 1: 7, 2: 11, 3: 14}), "cones",
           ("atoms == sorted((c & d) |", "[a & ~1 for a in atoms] == sorted(0 |"),
           ("CHECK((atoms[i] & 1) == (c & d));", "CHECK(true);"))
    yield ("prefix", case("kraft binary_tree", {10: 1}), "coding",
           ("if end > start:", "if False:"),
           ("CHECK(word[j].n / scale != word[i].n);", "CHECK(word[j].n / scale >= 0);"))
    # The code, entropy and price all agree. The first pair is suboptimal.
    yield ("sibling", case("huffman rational_gap", {
        2: "47/24", 3: "5/24", 4: "5/24", 5: "1/3", 6: "3/8"}), "coding",
        ("child in used or weights[child] < last", "child in used"),
        ("if (active[i]) CHECK(cmp(weights[child],weights[i]) <= 0);",
         "if (active[i]) CHECK(weights[child].n > 0);"))
    yield ("four_local", case("fourfun modular", {3: "3/2", 4: 1}), "coding",
           ("if a[s] * b[t] > g[s | t] * d[s & t]:", "if False:"),
           ("CHECK(cmp(mul(a[s],b[t]),mul(g[s|t],d[s&t])) <= 0);", "CHECK(d[s&t].n >= 0);"))
    yield ("pivot_sign", indefinite(), "graphs",
           ("if any(d.negative() for d in pivots):", "if False:"),
           ("CHECK(sign >= 0);", "CHECK(true);"))
    yield ("ldl", case("theta c5exact", {52: 1}), "graphs",
           ("if t * x - _ONE != entry:", "if False:"),
           ("CHECK(gr_equal(residual[i][j], zero));", "CHECK(true);"))
    yield ("null_column", case("theta c5exact", {72: 1}), "graphs",
           ("if pivots[j] == _ZERO and lower[i][j] != _ZERO:", "if False:"),
           ("CHECK(gr_equal(lower[i][k], zero));", "CHECK(true);"))
    yield ("product", case("pentagon c5", {12: 0}), "graphs",
           ("any(i != j and not _edge(i, j)", "any(i == j or not _edge(i, j)"),
           ("return i != j && !gr_edge(i, j, 5, 0);", "return i == j || !gr_edge(i, j, 5, 0);"))
    yield ("kkt", case("dmc z_third", {0: 2}), "channels",
           ("require(exp[0] == exp[1])", "pass"),
           ("if (mode != 3) CHECK(eq(powers[0],powers[1]));", "if (mode != 3) CHECK(true);"))
    # Nonstochastic first transition with P=Q. Its output and all losses agree.
    stage = [1, 1, 1, 0, 0, 0, 0, 0, 0]
    v = [2, 1, 1, *(["1/2"]*4), "1/2", "3/2", 1, 1, 1, 0, 0, 0, *stage, *stage]
    yield ("kernel", case("dpi reversible", payload=v), "channels",
           ("for row in w:\n            probability(row)", "for row in w:\n            pass"),
           ("ch_probability(w+i*y,y,false);", "CHECK(w[i*y].n>=0);"))
    yield ("map_decoder", case("fano binary", {
        5: 1, 7: "1/2", 9: 256, 11: 1}), "channels",
        ("mass > 0 and col[d] == max(col)", "mass > 0"),
        ("integer(counts[i*m+j],0,best)", "integer(counts[i*m+j],0,32)"))


def mutations():
    for key, values in ROWS.items():
        yield "truncated " + key, case(key, payload=values[:-1])
        if key.startswith("kraft ") and values[4] == "1":
            changes = {-1: 0}  # duplicate or extend the all-zero word
        elif key.startswith("sandwich "):
            changes = {-1: values[1]}
        elif key.startswith("pentagon "):
            changes = {-1: 0}
        else:
            changes = {-1: F(values[-1])+1}
        yield "corrupt " + key, case(key, changes)
    for name, data, *_ in predicates():
        yield name, data
    for key, changes in [
        ("shannon bad_monotone", {1: 0}), ("shannon vamos", {17: -1}),
        ("farkas shearer_mixed", {4: 3}), ("farkas han4", {14: "1/2"}),
        ("ingleton common_information", {19: 2}), ("subspace hamming743", {13: 4}),
        ("nonlinear and_or", {2: 11}), ("nonlinear and_or", {8: "1024/729"}),
        ("dmc z_half", {4: "1/2"}), ("dmc bsc", {12: "29/16"}),
        ("dpi erasures", {33: 3}), ("dpi erasures", {10: "1/4"}),
        ("dpi reversible", {30: -2}), ("pinsker balanced", {8: 0}),
        ("kraft binary64", {2: 2**54}), ("kraft binary_tight", {4: 0}),
        ("huffman rational_gap", {3: "1/5", 4: "1/5"}),
        ("theta c5exact", {1: -1}), ("theta c5outer", {0: 2}),
        ("sandwich c4", {3: 1}), ("sandwich c6", {6: 2}),
    ]:
        yield f"{key} at {changes}", case(key, changes)
    for value in ("+1", "01", "-0", "1/1", "0/2", "1/0", "1/-1", "1.0", "1e0",
                  "1/2/3", str(2**127), str(-2**127), "9"*512, "1/"+str(2**127)):
        yield "number " + value[:48], case("dmc bec", {0: value})
    line = case("dmc bec")
    for i, malformed in enumerate([
        b"", line[:-1], line+b"\n", line.replace(b" ", b"  ", 1),
        line.replace(b"bec", b"be\0c"), line.replace(b"bec", b"b\xff"),
        line.replace(b"bec", b"b"*64), line.replace(b" ", b"\t"),
        line.replace(b"\n", b"\r\n"), line.replace(b"1\n", b"01\n", 1),
        line.replace(b"dmc", b"unknown"), b"ITC1 0\n", BASE[:-1],
        BASE.replace(b"ITC1 62", b"ITC1 61"), BASE.replace(b"ITC1 62", b"ITC1 63"),
        b"ITC1 1\ndmc x" + b" 0"*8193 + b"\n", b"ITC1 1\ndmc x " + b"1"*262144 + b"\n",
        b"ITC1 2\n" + case("dmc bsc")[7:] + line[7:],
    ]):
        yield f"framing {i}", malformed
    yield "sum overflow", case("shannon bad_monotone", payload=[2, 0, *([2**126]*3), 0, 0, 0])
    yield "product overflow", case("fourfun modular", {3: 2**100, 7: 2**100})


def execute(command, expected=None):
    proc = subprocess.run(command, capture_output=True, check=False)
    if expected is None:
        if (proc.returncode == 1 and not proc.stdout and
                re.fullmatch(rb"rejected at line [0-9]+\n", proc.stderr)):
            return
    elif (not proc.returncode and not proc.stderr and
          proc.stdout == (sha256(expected).hexdigest()+"\n").encode("ascii")):
        return
    raise RuntimeError(f"{command}, exit {proc.returncode}, {proc.stdout!r}, {proc.stderr!r}")


def source_mutants(temp):
    # Work only on disposable copies. Every edit is independent.
    for directory in ("python", "c"):
        shutil.copytree(directory, temp/directory)
    good = Path("data/certificates.itc")
    bad = temp / "bad.itc"
    for name, data, module, py, c in predicates():
        bad.write_bytes(data)
        for folder, edit in [("python", py), ("c", c)]:
            suffix = ".py" if folder == "python" else ".c" if module == "verify" else ".h"
            target = temp / folder / (module + suffix)
            old = target.read_text()
            if old.count(edit[0]) != 1:
                raise ValueError(f"ambiguous source edit for {folder}/{name}")
            target.write_text(old.replace(*edit))
            if folder == "python":
                cmd = [sys.executable, "-I", "-O", "-B", "-W", "error", temp/folder/"verify.py"]
            else:
                cmd = [temp / "mutant"]
                subprocess.run([*shlex.split(os.environ.get("CC", "cc")), "-std=c11", "-O0",
                                "-Wall", "-Wextra", "-Werror", "-fsanitize=address,undefined",
                                "-fno-sanitize-recover=all", "-fno-omit-frame-pointer", "-no-pie",
                                temp/folder/"verify.c", "-o", *cmd], check=True)
            try:
                execute([*cmd, good], BASE)
                execute([*cmd, bad], data)
            except RuntimeError as error:
                raise RuntimeError(f"source mutation {name} in {folder}") from error
            target.write_text(old)
            yield folder


def main():
    base = subprocess.run(["build/arithmetic", "0"], capture_output=True, check=True)
    if base.stderr or base.stdout:
        raise RuntimeError("arithmetic boundary diagnostic")
    for invalid in range(1, 10):
        execute(["build/arithmetic", str(invalid)])
    print("checked arithmetic boundaries passed, 9 clean rejections")
    with TemporaryDirectory(dir="build") as directory:
        temp = Path(directory)
        trial = temp / "trial.itc"
        seen = set()
        for name, data in mutations():
            if data in seen:
                raise ValueError(f"duplicate mutation {name}")
            seen.add(data)
            try:
                verify(BytesIO(data))
            except ValueError:
                pass
            else:
                raise RuntimeError(f"Python accepted {name}")
            trial.write_bytes(data)
            for exe in ("build/verify", "build/verify-san"):
                try:
                    execute([exe, trial])
                except RuntimeError as error:
                    raise RuntimeError(f"C rejection failed for {name}") from error
        if len(seen) != 195:
            raise RuntimeError("input test inventory changed")
        print(f"record and framing mutants killed {len(seen)}/{len(seen)} in all three checks",
              flush=True)
        killed = list(source_mutants(temp))
        for folder in ("python", "c"):
            count = killed.count(folder)
            if count != 16:
                raise RuntimeError("source test inventory changed")
            print(f"{folder} predicate mutants killed {count}/{count}")
        total = len(seen) + len(killed)
        print(f"total {total}/{total}, 100%, sanitizer errors 0")


if __name__ == "__main__":
    main()
