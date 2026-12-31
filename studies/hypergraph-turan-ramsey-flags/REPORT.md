# Verification report: hypergraph Turán and K4 Ramsey flag certificates

Sixteen flag algebra certificates were verified in exact rational arithmetic. All checks pass. This report states what was proved, how it was checked, and where the claims stop.

## Certificate table

Sense "max" means the bound is an upper bound on the density. Sense "min" means the bound is a lower bound on the Ramsey multiplicity. Models are admissible isomorphism classes at the stated order. Blocks are PSD Gram matrices.

| ID | Problem | Sense | Bound (exact) | Decimal | Sharp | Models | Blocks |
|---|---|---|---|---|---|---|---|
| G01_mantel_n4 | Mantel: K3 density in graphs, n=4 | max | 1/2 | 0.500000000 | yes | 7 | 3 |
| G02_turan_K4_n5 | Turán: K4 density in graphs, n=5 | max | 2/3 | 0.666666667 | yes | 29 | 5 |
| G03_goodman_n3 | Goodman: K3 plus independent-3 density, n=3 | min | 1/4 | 0.250000000 | yes | 4 | 1 |
| G04_C5_in_triangle_free_n5 | C5 density in triangle-free graphs, n=5 | max | 24/625 | 0.038400000 | yes | 14 | 4 |
| G05_ramsey_K4_n6 | K4 Ramsey multiplicity, n=6 | min | 35938641/1250000000 | 0.028750912 | no | 156 | 14 |
| G06_ramsey_K4_n7 | K4 Ramsey multiplicity, n=7 | min | 145864159/5000000000 | 0.029172831 | no | 1044 | 39 |
| H01_F5_n6 | F5 density in 3-graphs, n=6 | max | 2/9 | 0.222222223 | yes | 55 | 7 |
| H02_K4_n5 | K4^(3) density, n=5 | max | 2865381099/5000000000 | 0.573076220 | no | 23 | 3 |
| H03_K4_n6 | K4^(3) density, n=6 | max | 5616656611/10000000000 | 0.561665662 | no | 964 | 6 |
| H04_K4minus_n5 | K4^(3)- density, n=5 | max | 1666666677/5000000000 | 0.333333336 | no | 11 | 3 |
| H05_K4minus_n6 | K4^(3)- density, n=6 | max | 1488975167/5000000000 | 0.297795034 | no | 106 | 5 |
| H06_C5tight_n6 | tight C5^(3) density, n=6 | max | 4682872413/10000000000 | 0.468287242 | no | 835 | 7 |
| H07_C5minus_n6 | C5^(3)- density, n=6 | max | 1266923751/5000000000 | 0.253384751 | no | 145 | 7 |
| H08_K4minus_F32_n6 | K4^- and F_{3,2} free density, n=6 | max | 1481481497/5000000000 | 0.296296300 | no | 91 | 5 |
| I01_induced_K4minus_n6 | induced K4^(3)- density, n=6 | max | 1629779251/2500000000 | 0.651911701 | no | 2136 | 7 |
| I02_induced_K4minus_in_K4free_n6 | induced K4^(3)- in K4^(3)-free, n=6 | max | 16/27 | 0.592592593 | yes | 964 | 6 |

Totals: 6,584 admissible isomorphism classes (4,615,193 labelled instances) and 122 PSD Gram matrices.

## Evidence

- Main verifier: 16 of 16 certificates PASS, exit 0, empty stderr. Model counts, labelled counts, tight-model counts, minimum slacks, PSD ranks and slack digests all match the claims inside each certificate.

- PSD checks: 122 of 122 Gram matrices pass exact rational LDL factorization with 3,191 positive pivots, 42 zero pivots and 0 negative pivots. A zero pivot forces a zero row, so no rank truncation is involved.

- Independent recheck: a second method recounts every model class and recomputes every slack. All 16 certificates PASS.

- Independent audit: a checker that shares no code with the verifier reads only the certificate JSON and re-derives all 6,584 classes, all objective values, all slacks and all 122 PSD factorizations. All 16 certificates PASS.

- Mutation testing: 259 of 259 mutants killed, 0 survivors, 0 crashes.

- Adversarial probes: 90 of 90 black-box attacks rejected, 0 escapes, 0 crashes. The attacks cover duplicate JSON keys after escape decoding, decimal and nonfinite literals, trailing newlines in rational strings, surrogate code points, type confusion and statement tampering.

- Reproducibility: `run_r4.sh` runs the verifier, the mutation suite and the recheck under three interpreter modes (-I -B, -I -O -B, -I -B -W error). All modes give byte-identical stdout, exit 0 and empty stderr.

- `SHA256SUMS` covers every committed file, and `sha256sum -c SHA256SUMS` exits 0.

- Floating point: the verification path uses only `int` and `Fraction`. The verifier reports `python_floats_used: false`. The numerical generator that produced the certificates uses floating point SDP solving, but it sits outside the proof path and no verified claim depends on it.

## Hardening applied after independent audit

An independent audit attacked an earlier revision and every finding was fixed before this release:

- Rational strings and certificate IDs are matched with full-string anchors, so trailing newlines and signed zero forms are rejected, and oversized integer strings are refused.

- The 16 published certificate statements (title, notes, novelty, objective, forbidden family, construction, bound) are bound to pinned hashes inside the verifier, the certificate inventory must match the published set exactly, and flag lists must be complete.

- The recheck closes all files cleanly under `-W error`, and `run_r4.sh` fails closed on any nonzero exit, any stderr output or any divergence between interpreter modes.

- Prose fields are checked for unpaired surrogates, decimal displays are rounded with an explicit digit limit, and bound descriptions distinguish exact certificates from numerical reports in the literature.

After hardening, the adversarial probe suite rejects 90 of 90 attacks, up from 73 of 90 before the fixes.

## Scope and novelty

All 16 results carry novelty tag N0: 16 N0, 0 N1, 0 N2. Every bound either reproduces a known value at the stated order or is weaker than a published bound. The six sharp bounds match the known extremal values exactly.

No result here claims priority over the literature, and `PRIOR_ART.md` lists the comparison for each target. The certificates prove finite-order flag bounds; asymptotic claims follow only where the bound is sharp and the construction matches.
