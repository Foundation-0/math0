# Thirteen Mutually Unbiased Frames, Glennie's Identity G_9 and Coordinate-Free Q_8 on J_3(O)

Exact verification of results on the Albert algebra J_3(O), the 27-dimensional Jordan algebra of Hermitian 3x3 octonion matrices with automorphism group F_4. Companion to the Glennie G_8 study in PR #519. All arithmetic is exact: integers, rationals and algebraic number fields. No floating point.

## Results

Proved in MANUSCRIPT.md and machine-checked by verify_j3o_g9_mubs.py (113 checks).

| Statement | Status |
|---|---|
| \|Q_8\| <= 4/27 on trace-free norm-2 triples, with equality characterisation | Proved |
| 13 pairwise mutually unbiased frames over Q(sqrt(3)) containing a maximal triple | Exact. Maximum 13 already known |
| Determinant law: 54*Phi_8(g,h,k) = det(g,h,k) mod 3 on all 286 triples | Exact |
| Stabiliser of a maximal triple: order 1, 27, 108 or 648 by labelling convention | Exact |
| Unbiased fourth frames form a smooth 12-manifold near four explicit solutions | Exact |
| Exactly four frames give four maximal triples; five pairwise maximal frames do not exist | Proved |
| G_8 = 2*grad_C Q_8 and the four G_9 pairings: 6*Q_8, 4*tr(A)*Q_8, 4*tr(B)*Q_8, 0 | Exact |
| Q_8 is the unique F_4-invariant of multidegree (3,3,3) vanishing on quaternionic triples | Proved two ways |
| Counterexample at multidegree (6,3,6) shows the degree restriction is necessary | Exact |
| sup<G_9,I> = 8/9 and sup\|G_8\|^2 = 32/81 | Proved |
| sup\|G_9\|^2 >= (50053 + 95489*sqrt(2329))/6718464, about 0.693362 | Lower bound exact. Equality is a numerical conjecture |
| Two-term coordinate-free formulas for Q_8 | Exact |

## Reproduce

```bash
python3 -I -B run_r4.py
python3 -I -B run_r4.py --check
sha256sum -c SHA256SUMS.txt
```

The first command runs the verifier and mutation gate in three interpreter modes, requires byte-identical output, and seals every file. It confirms 113/113 checks, 182/182 mutants killed, 335/335 sweep omissions detected and 5/5 command-line regression cases rejected. The script explore_j3o_mubs_g9.py is a non-certifying floating-point exploration and is not needed for any proof.
