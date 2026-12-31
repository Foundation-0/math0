"""Audit three published phase-matrix inputs for compatibility with a field product."""

from hashlib import sha256
from subprocess import check_output

BASE = (
    "https://raw.githubusercontent.com/DanilkaFish/VarTodd/"
    "409788270f9b46fe8deb95fb849d5ee5e4073d51/data/init_npy/gf_mult_Vandaele_wo_ancilla/"
)
CASES = [
    (
        5,
        3,
        "520",
        98,
        "ff67398cb21b258962e6a117a33965bd7692cb3bfea46dcfa8b0354a4fbca34e",
    ),
    (
        16,
        1,
        "1612310",
        567,
        "04ae09f0ea07273bf05734ee01260cbcc82ae2f764907d493761486d1eae8727",
    ),
    (
        64,
        57,
        "644310",
        5103,
        "ff6684674e54b2df4eeda94d67ce146438f759b6374233879e5ff922f865b6e6",
    ),
]


def rank(rows):
    pivots = {}
    for row in rows:
        while row:
            index = row.bit_length()
            if index not in pivots:
                pivots[index] = row
                break
            row ^= pivots[index]
    return len(pivots)


for m, axis, suffix, length, digest in CASES:
    url = BASE + f"gf2%5E{m}_{suffix}.npy"
    data = check_output(["curl", "-fsSL", "--retry", "2", "--max-time", "60", url])
    if sha256(data).hexdigest() != digest:
        raise ValueError(f"changed matrix for m={m}")
    # The three pinned files are numpy v1 C-order Boolean arrays.
    n = 3 * m
    offset = 10 + int.from_bytes(data[8:10], "little")
    if (
        b"'descr': '|b1', 'fortran_order': False" not in data[:offset]
        or len(data) - offset != length * n
    ):
        raise ValueError("unexpected encoding")
    rows = [0] * n
    for i in range(offset, len(data), n):
        term = data[i : i + n]
        if term[axis]:
            word = sum(v << j for j, v in enumerate(term))
            for j, v in enumerate(term):
                if v:
                    rows[j] ^= word
    actual = rank(rows)
    if actual != 2 * m - 2:
        raise ValueError((m, actual))
    print(f"m={m} axis={axis} slice_rank={actual} field_minimum={2 * m}")
