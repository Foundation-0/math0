# Exact tensor certificate receipt

| Evidence | Result |
|---|---|
| Full contractions per field | 64, 144, 324, 729 entries |
| Products | 7, 11, 15 exact and 23 as an upper bound |
| Binary two-by-two product | 36 optima in one orbit. Seven flips to the nearest optimum or ten to the textbook endpoint, then one merge |
| Cyclic three-by-three product | No Laurent deletion in the prescribed boxes. Binary orbit support minimum 153 |
| Ordered binary lift at that point | $2^{76(k-1)}$ solutions modulo $2^k$ |
| Sharp rational chart at $W$ | Minimum $\exp(2h)=3N^2+1$ for error at most $1/N$, $N\ge2$ |
| Source boundary | Eight verbatim blocks checked. `NO_FORCED_LINK` |

Both verifiers run offline from this directory with the standard library.
Each gave identical bytes across `-I -B`, `-I -O -B` and `-I -B -W error` with 0 B stderr and no bytecode cache.
The checksums cover the theory, sieve, independent audit, both verifiers and this receipt.
The results do not establish unrestricted three-by-three optimality or an addition record.
