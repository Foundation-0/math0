"""Illustration only. No verifier imports this module."""
from pathlib import Path
from sys import float_info

rows = Path("data/certificates.itc").read_text("ascii").splitlines()
record = next(line for line in rows if line.startswith("kraft binary64 "))
base, n, used, capacity, feasible, *lengths = map(int, record.split()[2:])
if (float_info.radix, float_info.mant_dig) != (2, 53):
    raise SystemExit("This demonstration requires binary64.")
naive = 0.0
for k in lengths:
    naive += float(base) ** -k
print(f"binary64 sequential sum = {naive}, feasible = {naive <= 1.0}")
print(f"exact sum = {used}/{capacity}, feasible = {bool(feasible)}")
if not (len(lengths) == n and naive == 1.0 and used == capacity + 1 and not feasible):
    raise SystemExit("unexpected demonstration output")
