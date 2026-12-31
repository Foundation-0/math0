"""Check the linear rulers obtained by the modular comparison."""
from collections import Counter
from pathlib import Path

# Additional rows cover two unsuccessful targets and the four large
# comparison entries in Gupta's Table 4. All numbers here are diameters.
expected = {
    (2, 20): 156, (2, 21): 174, (2, 22): 185, (2, 24): 231,
    (2, 50): 1081, (2, 124): 7036, (3, 50): 742, (3, 124): 4717,
}
expected.update({(3, n): d for n, d in enumerate(
    (87, 116, 119, 129, 144, 150, 161, 189, 197, 216), 19)})
source = Path(__file__).resolve().parents[1] / "data" / "parents.txt"
rows = source.read_text(encoding="ascii").splitlines()
for row in rows:
    g, n, span, family, q, factor, unit, *raw = row.split()
    a = list(map(int, raw))
    key = int(g), int(n)
    if family not in ("B", "R", "S") or expected.pop(key, None) != int(span):
        raise ValueError(f"unexpected comparison for {key}")
    if len(a) != key[1] or a != sorted(set(a)) or a[0] != 0 or a[-1] != int(span):
        raise ValueError(f"incorrect marks for {key}")
    frequencies = Counter(y-x for x in a for y in a if y > x)
    if max(frequencies.values()) > key[0]:
        raise ValueError(f"incorrect comparison ruler for {key}")
if expected:
    raise ValueError(f"missing comparisons {expected}")
print(f"Checked {len(rows)} ordinary rulers extracted from modular sets")
