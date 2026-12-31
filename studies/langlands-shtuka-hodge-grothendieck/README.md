# langlands-shtuka-hodge-grothendieck

This bundle asks what a filtered operator can recover and certifies four exact answers. Two independent exact-arithmetic implementations agree byte for byte across three interpreter modes, and 108 mutation controls all die. The sealed files sit in `bundle/`; `bundle/SHA256SUMS.txt` pins all eight.

## The four axes

| Axis | Certified result |
|---|---|
| A. Connecting map | A unit closing class reads the full Smith profile. The upper triangular lift loses exactly $I_T(r)-I_T(\min(r,v(t)))$ at depth $r$. At three steps the ratios (1/9, 2/9) share one sector yet give coupled types `(0,3,3)` and `(0,2,4)`, so neither the sector nor the trace selects the type. |
| B. Albert cubic | Exactly 29 continuous scalar readings recover all 84 entries, or 19 with the normalised pair fixed. The Jacobian has rank 29 over Q, dropping to 28 on any single deletion and to 19 with the pair fixed. Among 35 membership tests, 0 three-subsets and 140 four-subsets separate all eight octonion orders. The integral cone shows facet ranks 26/25 across 196608 facets. |
| C. Period sign | Trace self-duality does not force a positive period. The unique low short quaternion lattice is trace self-dual, yet the minimal counterexample with both turns has real dimension 8 and inertias `(8,0)` and `(4,4)`. Rigidity of the trace order and polarization are separate conditions. |
| D. Two flags | The first ambiguous symmetric square width is $4+\sum_{s\in S}(s+1)$, with threshold rank half the coefficient one-norm of $B_S$. This refines the unrestricted width $3+\sum_{s\in S}(s+1)$ of Hajdu and Tijdeman 2001 (`N0`) by exactly one, the symmetric factor $y-x$. |

## What is here

| File | Contents |
|---|---|
| `bundle/MANUSCRIPT.md` | full arguments for the four theorems |
| `bundle/STUDY_REPORT.md` | results, limits, prior art and verification detail |
| `bundle/verify_langlands_hg.py` | primary exact verifier |
| `bundle/independent_checks.py` | second verifier, zero shared code |
| `bundle/mutate_langlands_hg.py` | 108 mutation controls |
| `bundle/run_r4.py` | two-process comparison and fail-closed release runner |
| `bundle/langlands_hg_certificates.json` | 66 certificate fields, 55 computed and 11 specification |
| `bundle/R4_RECEIPT.json` | run receipt, status PASS with 108/108 killed |
| `bundle/SHA256SUMS.txt` | SHA-256 manifest pinning the eight files above |

## How to reproduce

```bash
cd studies/langlands-shtuka-hodge-grothendieck/bundle
sha256sum -c SHA256SUMS.txt
CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check --jobs 2
```

Check mode needs only a writable system temporary directory and also passes on a read-only bundle directory. A correct run prints `killed=108` and `total=108` with `PYCACHE=0`, then exits 0.

## Caveats

The checks are exact machine verifications; the assembly into theorems is a written proof, not formalised in a proof assistant. The finite period model leaves adelic existence open. Tamper evidence against coordinated re-sealing relies on the digest of `bundle/SHA256SUMS.txt` being anchored outside this bundle, which the pull request body does.
