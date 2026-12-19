# Statements

Notation. For a degree pair, p and q are the numbers of distinct row and column degrees, Rᵢ and Cⱼ the class sizes, and y = (α, β, γ) ∈ ℤ^{p+q+pq} in the order α, β, γ row-major. A row type h of degree d contributes the column e_{α(d)} + Σⱼ hⱼ e_{γ(d,j)}; a column type g of degree e contributes e_{β(e)} − Σᵢ gᵢ e_{γ(i,e)}; b = (R, C, 0). Admissible types are exactly those of the upstream `verify_duals.py`.

**Upstream (credited, unchanged).** z(13,15;3,4) = 114; the 6,019 degree pairs with 115 ones each admit an integer certificate (Howe, Huffman, Kohlmeyer, Kruer; archive by JENW1N).

**1. Translation.** For every upstream certificate, yᵀa ≥ 0 for every type column and yᵀb < 0, and the direct inequalities αᵢ + γᵢ·h ≥ 0, βⱼ − γ_{·j}·g ≥ 0, α·R + β·C < 0 also hold; the two tests agree on all 6,019 cases. *Checked by the verifier.*

**2. Support one.** A degree pair has a certificate of support 1 if and only if some class has no admissible type. *Proof.* If class d has no type, α_d = −1 and all else 0 satisfies every inequality vacuously and yᵀb = −R_d < 0. Conversely, a single nonzero γ coordinate gives yᵀb = 0; a single α_d with an admissible type h forces α_d ≥ 0 and so yᵀb ≥ 0; the same for β. ∎ Hence every pair with all classes populated needs support at least 2. 3,785 pairs have an empty class; 27 upstream certificates among them have support above 1.

**3. Hitting-set lower bound.** If x ≥ 0 is supported on admissible types and satisfies every equality outside D, then every certificate z has supp z ∩ D ≠ ∅. *Proof.* Otherwise 0 ≤ Σₜ xₜ zᵀaₜ = Σ_{r∉D} z_r b_r = zᵀb < 0. ∎ Therefore |supp z| ≥ τ(D₁, …, D_k), the minimum hitting-set size of any witnessed family.

**4. Exact minima.** For each of the 611 pairs listed in `CERT.json`, the stored certificate has support s and the stored witness family has τ ≥ s, so s is the minimum support over all real Farkas certificates of that pair, and every coordinate of the stored certificate is indispensable. *Checked by the verifier* (exact witness equalities, admissibility, nonnegativity, exhaustive hitting-set search below s; for s = 2 the bound is statement 2).

**5. Totals.** Over the corpus: 440 certificates strictly shorter, 2,829 nonzeros saved, total L1 norm down by 80,943, minimum-support histogram in `CERT.json`. Pairs not in the list keep the upstream certificate and no minimality is claimed for them.

Not claimed: anything about the value z(13,15;3,4) beyond the upstream result, runtime or byte savings, or minimality for unlisted pairs.
