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

All modes exit 0 with empty standard error. Standard output SHA-256: `--check-only` `97ccdf32524aa3f4fc6e4da4074aadb71d8df63be3ab07f1f36e1d3c2db47780`, `--self-test` `ffb841b414dcc09179a3e1e89e653a5e7d85a56a7e8ed05fe3900c2d61f14c13`.

| File | SHA-256 |
|---|---|
| `probe_erdos23_neighbors.py` | `57a2a3248fde1badacff264c737bc87629f71e1047ab5812ba54eba9c4cc26cb` |
| `ERDOS23_NEIGHBORS_CERT.json` | `d7747cd7af2bbb2198a492fc02cbab7af8b53675c21b28e880f3c62658b27ed1` |

Status: exact Python verified, plus a written argument. Not Lean kernel-checked beyond the earlier odd girth 7 development.

## Colour barrier (corrected)

With positive colours at most `c`, any three-point closed walk has length at most `3c`. So no three-point rule can exclude `C_(2k-1)` when `3c < 2k-1`.

The sharp threshold is `c_min(k) = ceil((2k-1)/3)`. The verifier checks it on the cycle for `k = 3..10` (receipt key `colour_barrier`).

The `k = 4` barrier survives: colours `{0,1,2}` cannot forbid `C_7`. It does not extend to `k = 5, 6`: four colours already forbid `C_9` via `(3,3,3)`, and five colours forbid `C_11` via `(3,4,4)`.

The pentagon multiplier in the B25 certificate is the exact rational `nu = 3672335/1 > 0`. The verifier rejects negative `nu` (self-test: 57 tampered inputs rejected).
