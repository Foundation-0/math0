# Odd girth 9 bipartization and stability

Exact certificates that a finite simple graph with odd girth at least 9 can be made bipartite by deleting at most `N^2/81` edges (`N` vertices), sharp on balanced `C_9` blow-ups. The same script embeds the odd girth 7 certificate, the five-cycle threshold certificate and the trade-off certificate. Erdos Problem 23 (the triangle-free case) stays open.

- `probe_erdos23_neighbors.py`: stdlib-only verifier, integers and `Fraction` only, no bare asserts, no floats.
- `ERDOS23_NEIGHBORS_CERT.json`: receipt written by `--write-cert`.
- `REPORT_GIRTH9_AND_STABILITY.md`: statements, status tags and limits.

## Reproduce

```
python3 -I -B probe_erdos23_neighbors.py --check-only
python3 -I -O -B probe_erdos23_neighbors.py --check-only
python3 -I -B -W error probe_erdos23_neighbors.py --check-only
python3 -I -B probe_erdos23_neighbors.py --self-test
```

All modes exit 0 with empty standard error. Standard output SHA-256: `--check-only` `4a7cd7bcad099e838bba178ae1ed84e27f9ca468d9c21a9058c7feda0e150531`, `--self-test` `c42abd0edcde0cb33155152d4a0ecdfd1c9c4a2b47c608a529c03a5bb32a4c75`.

| File | SHA-256 |
|---|---|
| `probe_erdos23_neighbors.py` | `bd969f16f62327684c96e929b52b91279c248867257eff58fd6aa32e03af01db` |
| `ERDOS23_NEIGHBORS_CERT.json` | `f9c071eb5f8baacfbff3a9734a401fd57ef956f83948a254e85d8a53372cc947` |

Status: exact Python verified, plus a written argument. Not Lean kernel-checked beyond the earlier odd girth 7 development.

## Colour barrier (corrected)

With positive colours at most `c`, any three-point closed walk has length at most `3c`. So no three-point rule can exclude `C_(2k-1)` when `3c < 2k-1`.

The sharp threshold is `c_min(k) = ceil((2k-1)/3)`. The verifier checks it on the cycle for `k = 3..10` (receipt key `colour_barrier`).

The `k = 4` barrier survives: colours `{0,1,2}` cannot forbid `C_7`. It does not extend to `k = 5, 6`: four colours already forbid `C_9` via `(3,3,3)`, and five colours forbid `C_11` via `(3,4,4)`.

The pentagon multiplier in the B25 certificate is the exact rational `nu = 3672335/1 > 0`. The verifier rejects negative `nu` (self-test: 57 tampered inputs rejected).
