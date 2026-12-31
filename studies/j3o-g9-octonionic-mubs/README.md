# Thirteen Mutually Unbiased Frames, Glennie's Identity G_9 and Coordinate-Free Q_8 on J_3(O)

Exact verification of results on the Albert algebra J_3(O), the 27-dimensional Jordan algebra of Hermitian 3x3 octonion matrices with automorphism group F_4. Companion to the Glennie G_8 study in PR #519. All arithmetic is exact: integers, rationals and algebraic number fields. No floating point.

## Results

Proved in MANUSCRIPT.md and machine-checked by verify_j3o_g9_mubs.py (116 checks).

| Statement | Status |
|---|---|
| \|Q_8\| <= 4/27 on trace-free norm-2 triples, with equality characterisation | Proved |
| 13 pairwise mutually unbiased frames over Q(sqrt(3)) containing a maximal triple | Exact. Maximum 13 already known |
| Determinant law: 54*Phi_8(g,h,k) = det(g,h,k) mod 3 on all 286 triples | Exact |
| Stabiliser of a maximal triple: order 1, 27, 108 or 648 by labelling convention | Exact |
| Unbiased fourth frames form a smooth 12-manifold near four explicit solutions | Exact |
| Exactly four frames give four maximal triples; five pairwise maximal frames do not exist | Proved |
| G_8 = 2*grad_C Q_8 and the four G_9 pairings: 6*Q_8, 4*tr(A)*Q_8, 4*tr(B)*Q_8, 0 (McCrimmon scale) | Exact |
| Q_8 is the unique F_4-invariant of multidegree (3,3,3) vanishing on quaternionic triples | Proved two ways |
| Counterexample at multidegree (6,3,6) shows the degree restriction is necessary | Exact |
| sup<G_9,I> = 8/9 and sup\|G_8\|^2 = 32/81 (McCrimmon scale) | Proved |
| sup\|G_9\|^2 >= (50053 + 95489*sqrt(2329))/6718464, about 0.693362 | Lower bound exact. Equality is a numerical conjecture |
| Two-term coordinate-free formulas for Q_8 | Exact |

## Normalisation (two scales, side by side)

This study states G_8 and G_9 in McCrimmon's doubled convention, {x,y} = xy+yx = 2(X o Y) with X o Y = (XY+YX)/2. The companion scalar study and its controls use the standard convention X o Y. The verifier computes one raw integer vector, G8x128, which is 128 times the standard G_8 and 64 times the McCrimmon G_8, and its part norm_scale checks both scales on the canonical triple. The two scales are:

| Quantity | Standard X o Y scale | McCrimmon {x,y} scale (used throughout above) |
|---|---|---|
| G_8 vector | G_8 = grad_C Q_8 = G8x128/128 | G_8 = 2*grad_C Q_8 = G8x128/64 |
| <G_8, C> | 3*Q_8 | 6*Q_8 |
| sup\|G_8\|^2 on spin-1 triples | 8/81 | 32/81 |
| \|G_8\|^2 on the unnormalized canonical triple | 72 | 288 |

McCrimmon's G_8 = 2*grad_C Q_8 is twice the standard grad_C Q_8 vector and its squared norm is four times larger (32/81 against 8/81). Equivalently, the standard vector is half the McCrimmon vector and its squared norm is one quarter as large. Replacing {x,y} by X o Y in the underlying H_8 slot scales G_8 by 1/2.

G_9 needs no such conversion: it is already McCrimmon's textbook G_9, with conversion factor 1. The proved sup|Q_8| = 4/27 and the 13 frames are scale-independent.

## Reproduce

```bash
python3 -I -B run_r4.py
python3 -I -B run_r4.py --check
sha256sum -c SHA256SUMS.txt
```

The first command runs the verifier and mutation gate in three interpreter modes, requires byte-identical output, and seals every file. It confirms 116/116 checks, 185/185 mutants killed, 335/335 sweep omissions detected and 5/5 command-line regression cases rejected. The script explore_j3o_mubs_g9.py is a non-certifying floating-point exploration and is not needed for any proof.
