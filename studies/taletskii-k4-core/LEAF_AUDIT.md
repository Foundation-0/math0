# Independent integer replay for the leaf certificate

The audit checks the finite inequalities in [LEAVES.md](LEAVES.md).
It shares the four data literals in [verify_leaves.py](verify_leaves.py).
The extractor reads their syntax without importing the verifier. The C++
program enumerates all labeled neighborhoods without symmetry pruning
and uses a separate polynomial calculation. This is a computational
cross-check. The reduction from graphs to local cases is still a
mathematical argument.

## Replay

Run from the directory containing the audit files with Python 3.10 or
newer and g++ supporting C++20. Change the argument `verify_leaves.py`
to its relative path if needed. The binary and test inputs live in a
temporary directory outside the checkout.

```sh
python3 -I -B -W error - verify_leaves.py <<'PY'
from pathlib import Path
from subprocess import check_output, run
from sys import argv, executable
from tempfile import TemporaryDirectory

extract = [executable, "-I", "-B", "-W", "error", "extract_leaves.py"]
data = check_output(extract + [argv[1]])
with TemporaryDirectory(dir="/tmp") as tmp:
    program = Path(tmp) / "check_leaves"
    run(["g++", "-std=c++20", "-O3", "-Wall", "-Wextra", "-Werror", "-pedantic",
         "-fsanitize=signed-integer-overflow", "-fno-sanitize-recover=all",
         "check_leaves.cpp", "-o", program], check=True)
    run([program], input=data, check=True)

    bad = Path(tmp) / "malformed.py"
    bad.write_text("SCALE = 1000000\n", encoding="utf-8")
    if run(extract + [bad], capture_output=True).returncode != 2:
        raise RuntimeError("missing tables")
    rows = data.splitlines()
    faults = [rows[:-1], rows + [b"0"], rows[:4] + [rows[3]] + rows[5:]]
    for index, value in [(1, b"-2000000"), (1, b"2000001"), (3, b"-1")]:
        changed = rows.copy()
        changed[index] = value + b" " + rows[index].split(maxsplit=1)[1]
        faults.append(changed)
    for fault in faults:
        result = run([program], input=b"\n".join(fault), capture_output=True)
        if result.returncode != 1 or not result.stderr.startswith(b"Audit failed."):
            raise RuntimeError("unexpected response to a planted fault")
PY
```

The expected output for the study tables is

```text
integral 4145297/24000000
integral 3810963/24000000
1149 labeled patches, 560351 boundaries, 5985835 completions
minimum coefficient 11616256
```

The first two lines give the vertex and leaf integrals respectively.
Each must be below $421/2430$. The input consists of a scale and a count
of 47 flow keys, then the vertex and leaf tables, then one row per key.
Each table has four consecutive triples. Keyed rows start with the common
neighbor count and two strictly increasing state indices. Both readers
check dimensions, uniqueness, index ranges and coefficient limits.
Every unequal lookup must exist.

## Enumeration and arithmetic

For a neighborhood missing just one of the ten edges among five neighbors,
the replay retains both orientations of the case with one trial and one
additional vertex. Each eligible class gets a distinct selected exterior
vertex adjacent to its members. Computing degrees of the resulting selected
subgraph tests crossings and determines matched status directly. A blocked
vertex is forbidden and has state two, so the checker can represent any
blocking reason by setting its failure bit.

On eighth $k$, write $X=k+(k+1)t$ and $D=8(1+t)$. The factors for a
selected edge, a success and a failure are $X,D+X,D-X$. Complete to five
factors with copies of $D$. For a derivative term remove one $X$ or one
$D+X$ before completing to five. The quarter variable is
$q=((k\bmod 2)+((k\bmod 2)+1)t)/(2+2t)$. Clearing the quadratic
denominator gives the normalization $4\cdot8^5(1+t)^7$, one sixteenth
of the normalization in the Python verifier.

The absolute coefficient sum is submultiplicative. Each of the five
linear factors has sum at most 31. A scaled table entry has absolute
value at most $2\cdot10^6$. The three quadratic basis polynomials have
sums at most 16, 12 and 9. Each completion uses at most 11 table terms
counting multiplicities. Each of at most six derivative terms has bound
$4\cdot10^6\cdot4\cdot16\cdot31^4$ because at least one factor is $D$.
There are at most $2^8$ completions at a boundary, since the patch size
plus its retained trial count is at most eight. The resulting bound for
every partial sum is 6,298,738,299,392,000,000, below the signed 64-bit
limit. The program checks that bound at compile time.
