# Study report: rational Spin(3) irreps, chirality invariants, F2 homology

Proofs are in `MANUSCRIPT.md`. The program `verify_spin3_homology.py` rechecks, with integers and fractions only: the exact algebra (explicit matrices up to l = 4, couplings, contractions on the listed clusters, dimension counts up to degree 11, and the codes with d = 3, 5, 7); the theorem statements, overview tables and key formulas in both documents, against templates filled in with computed values; every entry of the form `key = value`; and the certificate data, against a recomputation. The program `run_r4.py` adds the comparison of raw bytes and the checksum manifest. The programs do not check the written proofs. In particular the general arguments, for all degrees l, all point clouds and all discs, remain subject to mathematical peer review. The other prose is only protected against unnoticed change by a digest for each section. Tags: `N0` known, `N1_prov` no source found in a short search, `N2_prov` new theorem of independent weight (none claimed).

## 1. Theorems

| No. | Result | Tag |
|---|---|---|
| 1 | D^l(q) has a form over Z[w,x,y,z], homogeneous of degree 2l, multiplicative, harmonic on R^4; the degree is minimal on S^3 | `N0` |
| 2 | For every l there is a rational basis with D^l(q)^T D^l(q) = \|q\|^(4l) I and entries in Q[w,x,y,z]; no square roots at all | `N1_prov` |
| 3 | Derivative at 1 is (2l I, 2J_1, 2J_2, 2J_3); the sum of squares of the partial derivatives is 4l(2l+1)\|q\|^(4l-2) I | `N1_prov` |
| 4 | The angle has derivative of pole order one at R = I; log R = f(u)(R-R^T)/2 with rational series f; the Cayley chart is rational and regular at I | `N0` |
| 5 | C(D tensor D) = \|q\|^(2(l1+l2-L)) D C with rational C; the norm of C modulo squares is an invariant; 12/65 couplings have a rational normalised form | `N0`, (c) `N1_prov` |
| 6 | Multipole parity (-1)^l; distances and even contractions agree on X and -X; odd contractions change sign; chirality is detected by invariants that are homogeneous of odd degree | `N0` |
| 7 | Odd triple contractions with a repeated degree vanish on one channel and on one shell; (2,3,4) is the first distinct odd triple | `N0`, shell form `N1_prov` |
| 8 | Mechanisms (2,3,4) on generically 4 points, (3,4,6) on generically 12 points, and (2,2,3) with two second-rank tensors [HKL] | `N0` |
| 8 | Clusters whose first nonzero odd triple is (1,1,1), (1,2,2), (2,2,3), (2,3,4), (3,4,6), with one exact normalisation, integer closed forms, and the corrected factor U - 3P | `N1_prov` |
| 9 | Disphenoids: order 3 needs degree 4, order 4 needs only degree 3, degree 2 never suffices | `N1_prov` |
| 10 | Least degree of a nonzero permutation invariant pseudoscalar is 7 with a fixed origin, and 9 if also translation invariant; both attained by 4 points | `N1_prov` |
| 11 | No finite band limit detects all chiral clouds | `N1_prov` |
| 12 | Equal syndromes: homologous iff L_Z(e1+e2) = 0 iff e1+e2 = c H_X; exactly one type of certificate exists, possibly with several witnesses | `N0` |
| 13 | For every properly 3-coloured triangulated disc with triangular boundary, each restriction is a chain map and an isomorphism on H_1, both of dimension 1 | `N0` / `N1_prov` |
| 14 | Exact sequences: colour code = two (or three) restricted codes with matching conditions | `N1_prov` |
| 15 | Restricted complexes have a nontrivial cycle of weight 1 for d = 3, 5, 7; least cocycle weights 2, 3, 4 | `N1_prov` |

## 2. Key exact invariants

Part I.

* Denominators of the orthogonal form: `P1.orthonormal_den.l1 = 1`, `P1.orthonormal_den.l2 = 3`, `P1.orthonormal_den.l3 = 75`, `P1.orthonormal_den.l4 = 35`.
* Jacobian constants 4l(2l+1): `P1.jacobian_square.l1 = 12`, `P1.jacobian_square.l2 = 40`, `P1.jacobian_square.l3 = 84`, `P1.jacobian_square.l4 = 144`.
* Series of f: `P1.taylor = 1,2/3,8/15,16/35,128/315`. Pade [1/1]: `P1.pade1_p = 1,-2/15`, `P1.pade1_q = 1,-4/5`, error `P1.pade1_error = 16/525`. The denominator is positive for 0 <= u <= 3/4, with least value `P1.pade1_least_denominator = 2/5`.
* Couplings: `P1.cg_count = 65` triples, `P1.cg_rational_isometries = 12` with rational normalisation, `P1.racah_entries = 1439` entries compared with the Racah formula.

Part II.

| Cluster | First odd triple | Exact value | Gap to the mirror image |
|---|---|---|---|
| T1 | `P2.first.T1 = 111` | `P2.value.T1 = -14976000` | `P2.margin.T1 = 29952000` |
| T2 | `P2.first.T2 = 122` | `P2.value.T2 = -4718592` | `P2.margin.T2 = 9437184` |
| T3 | `P2.first.T3 = 223` | `P2.value.T3 = -2548039680000` | `P2.margin.T3 = 5096079360000` |
| T4 | `P2.first.T4 = 234` | `P2.value.T4 = -57532697542656000` | `P2.margin.T4 = 115065395085312000` |
| T5 | `P2.first.T5 = 346` | `P2.value.T5 = -28646805215170599793459200000` | `P2.margin.T5 = 57293610430341199586918400000` |

* Twelve point factor. With U = a^4+b^4+c^4, P = a^2b^2+b^2c^2+c^2a^2 and V = (a^2-b^2)(b^2-c^2)(c^2-a^2), on T(a,b,c), generically 12 points and counted with multiplicity, the contraction I_346 is a constant times abc V (U - 3P). Equation 16 of [HKL] prints U - 4P. At (1,2,3) and (1,2,4) the exact factor is `P2.quartic.at_123 = -49`, `P2.quartic.at_124 = 21` and the printed one is `P2.quartic.cited_at_123 = -98`, `P2.quartic.cited_at_124 = -63`. These pairs are not proportional, so the difference is an algebraic correction and not a normalisation.
* Relation to [HKL], equations 8 to 18 and 25: the contractions (2,3,4) on four points, (3,4,6) on twelve points, (2,2,3) with two second-rank tensors, (1,1,1) and (1,2,2) are established there and are tagged `N0`. The unified integer ladder T1 to T5, the exact rational normalisations and the corrected factor are tagged `N1_prov`.
* Dimensions in the free algebra on the multipole components, degrees 0 to 11: `P2.count_uncentred = 1,0,2,0,7,0,23,3,77,32,261,181` and, centred, `P2.count_centred = 1,0,1,0,3,0,8,0,22,4,62,22`. These are free-algebra dimensions, not dimensions of invariants in the coordinates of four points, which can be smaller.
* Least odd degrees: `P2.min_degree_uncentred = 7` with a fixed origin, `P2.min_degree_centred = 9` with translation invariance. The smaller odd degrees `P2.empty_odd_degrees_uncentred = 1,3,5` and `P2.empty_odd_degrees_centred = 1,3,5,7` were each inspected and have dimension 0.
* Theorem 10 asserts the existence of a nonzero polynomial that is odd under inversion and invariant under rotations and permutations. It is not a universal chirality detector: with a fixed origin such a polynomial can be nonzero on an achiral set, and by Theorem 11 no finite band limit detects all chiral clouds.

Part III (n, k, distance).

* Surface codes: `P3.params.surface_d3 = 9,1,3`, `P3.params.surface_d5 = 25,1,5`, `P3.params.surface_d7 = 49,1,7`.
* Colour codes: `P3.params.color_d3 = 7,1,3`, `P3.params.color_d5 = 19,1,5`, `P3.params.color_d7 = 37,1,7`. Control: `P3.params.toric_3 = 18,2,3`.
* Enumerated: `P3.exhaustive_pairs.surface_d3 = 16384` and `P3.exhaustive_pairs.color_d3 = 2048` pairs for d = 3, `P3.cycles.surface_d5 = 8192` and `P3.cycles.color_d5 = 1024` cycles for d = 5. These loops use the X convention (X chains, syndrome by H_Z); the rank proof covers both X and Z chains. For d = 7 the proof is by ranks and the enumeration is a sample.
* Restricted complexes (edges, 0-cells, 2-cells): `P3.restricted.d3 = 4,2,1`, `P3.restricted.d5 = 10,6,3`, `P3.restricted.d7 = 19,12,6`. Least cycle weight 1: `P3.systole.d3 = 1`, `P3.systole.d5 = 1`, `P3.systole.d7 = 1`. Least cocycle weight (d+1)/2, verified only at d = 3, 5, 7: `P3.cosystole.d3 = 2`, `P3.cosystole.d5 = 3`, `P3.cosystole.d7 = 4`.
* Theorem 13 in general. If K has F interior vertices then it has T = 2F+1 triangles, and (T+1)/2 = F+1 edges avoid a given colour. Propagating a relation through the connected dual graph, from the zero values at the outer vertices, shows that the F interior stars are independent, so the source H_1 has dimension T - 2F = 1. The same propagation shows that the F rows of the target boundary maps are independent, so the target H_1 has dimension (F+1) - F = 1. The all-triangles cycle projects to the single outer edge, which pairs to 1 with the all-edges cocycle, so the induced map is an isomorphism. This argument does not use the tables for d = 3, 5, 7.

## 3. Corrections to natural expectations

* The derivative of D^0 is zero. On R^4 the coupling identity needs a power of |q|^2.
* The singularity at R = I is removable only for composites, not for the angle or the axis. D^l is already polynomial in the entries of R.
* Triples (1,1,1), (1,2,2), (2,2,3) need two or more radial channels. Degree 4 is necessary on disphenoids only for contractions of three multipoles.
* The pairing test and the stabiliser test are equivalent for equal syndromes; neither is needed on top of the other.
* The restriction of a colour code preserves homology but not distance.
* The quartic factor on twelve points is U - 3P, not U - 4P as printed in equation 16 of [HKL].

## 4. Files and reproduction

| File | Content |
|---|---|
| `MANUSCRIPT.md` | statements and proofs |
| `spin3_chirality_homology_certificates.json` | bases, polynomials, couplings, clusters, check matrices, witnesses; integers and fraction strings only |
| `verify_spin3_homology.py` | verifier; `--json`, `--facts`, `--emit` |
| `mutate_spin3_homology.py` | perturbation suite; `--json`, `--jobs N`; `--reseal` applies false statements and weakened checks to a copy on disk and requires a fresh `run_r4.py --write` to refuse them |
| `run_r4.py` | complete run; `--write` or `--check`, `--jobs N`; the receipt and the checksum file are replaced only after a complete pass |

```
python3 -I -B verify_spin3_homology.py
python3 -I -B mutate_spin3_homology.py --jobs 2
python3 -I -B run_r4.py --check --jobs 2
sha256sum -c SHA256SUMS.txt
```

`--emit` recomputes the certificate from first principles. The last mathematical check of the verifier compares the stored data with this recomputation after canonical serialisation, so white space is ignored there; `run_r4.py` compares the raw bytes. The verifier needs Python 3.10 or later (3.12 for the perturbation suite) and no other package.

## 5. Limits

Explicit matrices cover l <= 4, and couplings cover degrees up to 4. The order and degree statements for point clouds are exact, but nothing is claimed about numerical conditioning. The value (d+1)/2 for cocycles in Theorem 15 is verified at d = 3, 5, 7, not proved in general. Matching digests and checksums show that files belong together; they do not show who wrote them or that a proof is correct. The literature search was brief, so all provisional tags may change.

## References

* [HKL] A. B. Harris, R. D. Kamien, T. C. Lubensky, Molecular chirality and chiral parameters, arXiv:cond-mat/9901174, equations 8 to 18 and 25 of version 2. The other references are listed in `MANUSCRIPT.md`.
