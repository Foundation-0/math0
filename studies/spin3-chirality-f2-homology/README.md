# spin3-chirality-f2-homology

This study collects fifteen exact theorems in three parts: rational polynomial representations of Spin(3) on R^4, parity-odd chirality invariants of point clouds in R^3, and F2 homology of surface and colour codes. Every number stated in the documents is recomputed by the shipped verifier with integers and fractions only.

The eight sealed files sit in `bundle/` and are covered by the manifest `bundle/SHA256SUMS.txt`; `bundle/R4_RECEIPT.json` records one complete passing run. The programs check the theorem statements, the overview tables and the certificate data against a recomputation. The written proofs for all degrees, all clouds and all discs remain subject to mathematical peer review.

## The fifteen theorems

| No. | Result |
|---|---|
| 1 | D^l(q) has entries in Z[w,x,y,z], homogeneous of degree 2l, multiplicative, harmonic on R^4; the degree is minimal on S^3 |
| 2 | For every l a rational basis with D^l(q)^T D^l(q) = \|q\|^(4l) I and entries in Q[w,x,y,z]; no square roots at all |
| 3 | Derivative at 1 is (2l I, 2J_1, 2J_2, 2J_3); Jacobian identity with the constant 4l(2l+1) |
| 4 | The angle has a pole of order one at R = I; log R = f(u)(R - R^T)/2 with a rational series f; the Cayley chart is rational and regular at I |
| 5 | C (D tensor D) = \|q\|^(2(l1+l2-L)) D C with rational C; 12 of the 65 couplings up to degree 4 have a rational normalised form |
| 6 | Multipole parity (-1)^l; odd contractions change sign under X -> -X; chirality is detected only by invariants homogeneous of odd degree |
| 7 | Odd triple contractions with a repeated degree vanish on one channel and on one shell; (2,3,4) is the first distinct odd triple |
| 8 | One ladder T1 to T5 with exact integer values and rational normalisations; on twelve points I_346 is a constant times abc V (U - 3P) |
| 9 | Disphenoids: order 3 needs degree 4, order 4 needs only degree 3, and degree 2 never suffices |
| 10 | Least degree of a nonzero permutation-invariant pseudoscalar: 7 with a fixed origin, 9 with translation invariance; both attained by 4 points |
| 11 | No finite band limit detects all chiral clouds |
| 12 | Equal syndromes: homologous iff L_Z(e1+e2) = 0 iff e1+e2 = c H_X; exactly one type of certificate exists |
| 13 | On every properly 3-coloured triangulated disc with triangular boundary, T = 2F+1 and each restriction is a chain map inducing an isomorphism on H_1, both of dimension 1 |
| 14 | Exact sequences: the colour code is two or three restricted codes with matching conditions |
| 15 | Restricted complexes have a nontrivial cycle of weight 1 for d = 3, 5, 7; least cocycle weights 2, 3, 4 |

## The correction to equation 16 of HKL

On the twelve-point family T(a,b,c), with U = a^4+b^4+c^4, P = a^2b^2+b^2c^2+c^2a^2 and V = (a^2-b^2)(b^2-c^2)(c^2-a^2), the contraction I_346 is a constant times abc V (U - 3P). Equation 16 of Harris, Kamien and Lubensky, arXiv:cond-mat/9901174 version 2, prints the factor as U - 4P.

At (a,b,c) = (1,2,4) the exact factor U - 3P takes the value +21 and the printed U - 4P takes -63, opposite signs. At (1,2,3) the values are -49 and -98. The two pairs are not proportional, so the difference is an algebraic correction and not a change of normalisation. Harmonicity forces the same conclusion: U - rP is harmonic in (a,b,c) only for r = 3.

## The general disc argument

Theorem 13 is proved for every triangulated disc with triangular boundary and a proper three-colouring, not only for the distances d = 3, 5, 7. Counting edges and triangles gives T = 2F+1 triangles for F interior vertices, and (T+1)/2 = F+1 edges avoid a given colour.

Propagating a relation through the connected dual graph, from the zero values at the outer vertices, shows that the F interior stars are independent, so the source H_1 has dimension T - 2F = 1. The same propagation makes the target rows independent, so the target H_1 has dimension (F+1) - F = 1.

The all-triangles cycle projects to the single outer edge, which pairs to 1 with the all-edges cocycle, so the induced map is an isomorphism.

## Reproduction

```bash
cd studies/spin3-chirality-f2-homology/bundle
python3 -I -B verify_spin3_homology.py
python3 -I -B mutate_spin3_homology.py --jobs 2
python3 -I -B run_r4.py --check --jobs 2
sha256sum -c SHA256SUMS.txt
```

Python 3.10 or later (3.12 for the perturbation suite), standard library only. The verifier flag `--emit` recomputes the certificate from first principles, and the last check compares the stored data with this recomputation.

`run_r4.py --check` reruns everything and compares raw bytes against the stored receipt and checksums, exiting nonzero on any mismatch. `sha256sum -c` must print seven OK lines.

## Files

| File | Content |
|---|---|
| `bundle/MANUSCRIPT.md` | statements and proofs |
| `bundle/STUDY_REPORT.md` | overview, key exact invariants, corrections, limits |
| `bundle/spin3_chirality_homology_certificates.json` | bases, polynomials, couplings, clusters, check matrices, witnesses; integers and fraction strings only |
| `bundle/verify_spin3_homology.py` | verifier; `--json`, `--facts`, `--emit` |
| `bundle/mutate_spin3_homology.py` | perturbation suite; `--json`, `--jobs N`, `--reseal` |
| `bundle/run_r4.py` | complete run; `--write` or `--check`, `--jobs N` |
| `bundle/R4_RECEIPT.json` | receipt of the recorded passing run |
| `bundle/SHA256SUMS.txt` | SHA-256 manifest covering the other seven files |

## Limits

Explicit matrices cover l <= 4 and couplings cover degrees up to 4. The cocycle value (d+1)/2 of Theorem 15 is verified at d = 3, 5, 7, not proved in general. Matching digests show that files belong together; they do not show who wrote them or that a proof is correct. Nothing is claimed about numerical conditioning, decoders or noise models.
