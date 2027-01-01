# Positive-part differences on small point sets

For a finite `S` in `Z^d`, `D_+(S)` is the set of coordinatewise positive parts `(x - y)_+`. The least size `h(n)` over `n`-point sets is `1, 2, 3, 4, 5, 6, 6, 7, 8, 8` for `n = 1..10`, so `h(n) = n - 1` for `n = 7, 8, 9` and fails at `n = 10`. The report also proves the three-layer band upper bound (Band Theorem).

- `verify_posdiff_why_peel.py`: stdlib-only exact verifier, integers only.
- `REPORT_POSDIFF_R2.md`: results, proofs and open items. `h(11) = 9` rests on a compiled run that this script does not reproduce.

## Reproduce

```
python3 -I -B verify_posdiff_why_peel.py
python3 -I -O -B verify_posdiff_why_peel.py
python3 -I -B -W error verify_posdiff_why_peel.py
```

Each exits 0, takes about 9 s, with identical standard output (1758 bytes, SHA-256 `311ad3abe6a1987c361e1f2bb4b8ee9e7350f060c32dbf4ac63c8cc658eb58a4`).

| File | SHA-256 |
|---|---|
| `verify_posdiff_why_peel.py` | `c6437f06fe237e164f8cf6542b3c2f47b1a462b05639183daf6c23092dd06a39` |

This extends the small-n results in [Math0 #307](https://github.com/Foundation-0/math0/pull/307).
