# Exact lower bounds for complex and real Grothendieck constants at finite order

This study certifies strict lower bounds on the Grothendieck constants $K_G^{\mathbb C}(d)$ at complex orders 2 through 6 and $K_G^{\mathbb R}(d)$ at real orders 9 and 10, plus two historical global bounds. Every check runs in exact rational arithmetic in stock Python 3.10 or later: no GPU, no proof assistant, no external solver, no network.

The two genuine finite-rank improvements are real orders 9 and 10. They extend the orders 4 through 8 series of the prior finite-rank meridian proof (`Foundation-0/math0#502`):

| Real order | Certified lower bound | Critical cubic | Gaussian transfer |
|---:|---:|---:|---:|
| 9 | **1.645078777822548** | 1.6404747180257 | 1.625708498 |
| 10 | **1.657152619501032** | 1.6526752105220 | 1.639133323 |

Complex orders 3 through 6 improve the shifted-projection baseline but lie strictly below the transferred Heilman–Jones–Malavolta Theorem 7.1 bounds (arXiv:2609.25462), so they are not improvements on the cited literature:

| Complex order | Certified lower bound | Shifted baseline | Transferred HJM Thm 7.1 |
|---:|---:|---:|---:|
| 2 | 1.175443971182049 | 1.1525940310166 | 1.160778349648 |
| 3 | 1.219319986792389 | 1.2107736425518 | 1.229010158722 |
| 4 | 1.251721606631756 | 1.2412578785619 | 1.266782489288 |
| 5 | 1.271720640068918 | 1.2599873287394 | 1.290830638180 |
| 6 | 1.285285111635076 | 1.2726535967372 | 1.307503140526 |

A second certificate proves ceilings for the single-radial-weight method at complex orders 3 through 6: 1.219320120, 1.251721780, 1.271720860 and 1.285285390. Each ceiling lies strictly below the transferred Theorem 7.1 bound at the same order, so this method cannot match Theorem 7.1 at these orders even with arbitrarily many harmonic levels. The ceilings limit the method only, not $K_G^{\mathbb C}(d)$.

The two global results, $K_G^{\mathbb C}>1.355846325973233$ and $K_G^{\mathbb R}>1.696629879162431$, are historical improvements that sit below the current records. Neither is claimed as a record.

## Files

| File | Role |
|---|---|
| `REPORT.md` | Full mathematical proof, sections A through F, with the prior-work comparison |
| `verify_complex_grothendieck.py` | Standalone exact-rational verifier for all 11 certificates |
| `cert_*.json.gz` | Eleven compressed integer certificates |
| `audit_mutations.py` | Division and power purity audit plus the mutation suite |
| `audit_results.txt` | Transcript of the audit run |
| `run_parity.sh` | Three-mode replay with byte-identity check; takes an optional output directory |
| `r4_plain.txt`, `r4_optimized.txt`, `r4_warnings.txt` | Byte-identical outputs of the three replay modes |
| `SHA256SUMS` | SHA-256 of every study file except itself |

## Replay

```bash
cd studies/grothendieck-real-9-10-complex-radial
sha256sum -c SHA256SUMS
python3 -I -B verify_complex_grothendieck.py
sh run_parity.sh
python3 -I -B -W error audit_mutations.py
```

`run_parity.sh` also accepts an output directory argument, so it runs from a read-only copy: `sh run_parity.sh /tmp/parity_out`.

## Verification

All three replay modes (`-I -B`, `-I -O -B`, `-I -B -W error`) exit 0 with empty stderr and byte-identical stdout, SHA-256 `a1622132e686243c7b1c4ea063327b762aab7ca010f84ef309e34eee5d8bf9ad`.

The mutation audit rejects 386 mutants with zero survivors: 299 table or record consistency kills and 87 mathematical-inequality kills, including 22 inequality probes that bypass every table and record comparison and call the low-level checking routines directly.

The runtime trace covers 124 of 124 true-division sites (256,781 exact Fractions) and 142 of 142 power sites (4,612,681 exact integer or Fraction results), so no float appears anywhere, including from negative variable exponents.

The full proofs, the prior-work comparison and the replay details are in [REPORT.md](REPORT.md).
