# Certified PG(2,q) arcs, monogenic S_8 field 193c, Eichler 288-qubit lifts, and compact-CFI chiral separation

This study packages a self-contained, independently audited exact verifier together with its full audit report. The verifier uses only exact integer, rational (`fractions.Fraction`) and finite-field arithmetic: zero floating-point literals, zero bare `assert` statements, no project imports and no input files. All mathematical inputs are embedded. All work was done locally with `WEIGHTS=0`; no model weights or external services were used.

## Contents

- `verify_pg2q89_97_19p_s8_193c_s5xs7_157_chiral_cfi_certified.py` -- certified standalone exact verifier (all checks raise `ArithmeticError` on failure; a successful run prints `ALL_CHECKS_PASSED`).
- `AUDIT_REPORT.md` -- full independent audit: scopes, definitions, proofs, repairs and qualifications behind every check.

## Reproduction (3 modes, byte-identical stdout)

From the repository root, with `WEIGHTS=0`:

```
python3 -I -B studies/certified_pg2q_19p_monogenic_s8_eichler288_chiral_cfi/verify_pg2q89_97_19p_s8_193c_s5xs7_157_chiral_cfi_certified.py > /tmp/m1.out
python3 -I -O -B studies/certified_pg2q_19p_monogenic_s8_eichler288_chiral_cfi/verify_pg2q89_97_19p_s8_193c_s5xs7_157_chiral_cfi_certified.py > /tmp/m2.out
python3 -I -B -W error studies/certified_pg2q_19p_monogenic_s8_eichler288_chiral_cfi/verify_pg2q89_97_19p_s8_193c_s5xs7_157_chiral_cfi_certified.py > /tmp/m3.out
sha256sum /tmp/m1.out /tmp/m2.out /tmp/m3.out
```

All three modes must exit 0 and produce identical stdout SHA-256
`9508f41802ed29d555e678a3db6ee31f97266781f7df4ddccb85015f005cb1c5`
(18362 bytes, empty stderr, CPython 3.14.8). Staged verifier SHA-256:
`01f20e9060fda92044f8ef5d023a8d7554034d4fdda214f553cce309002ca068`.

## The four certified pillars

### Pillar 1: Projective plane arcs q = 73..127, exact t_2(2,19) = 10, rank colorings, bisecant spectra

- Certifies all 9 complete arcs (q = 73, 79, 83, 89, 97, 101, 103, 109, 127) with zero collinear triples, zero uncovered external points, and inclusion-minimality via exact deletion counts; plus symmetry-restricted optimality of the PG(2,89) k = 27 and PG(2,97) k = 26 arcs under their displayed subgroups (exhaustive normalized census: 1760/605 and 3076/392 trials, none complete).
- Proves the exact unrestricted value t_2(2,19) = 10 by a lossless PGL(3,19) frame-orbit search: 28,696 pair extensions, 117 six-arc classes, and 17,354 / 812,467 / 13,976,898 trials at depths 7/8/9 with minimum uncovered counts 87 / 40 / 9, so no complete 9-arc exists.
- Certifies all 12 rank-coloring word values (including Thue-Morse 151, Rudin-Shapiro 55, period-doubling 53 at n = 35, and n = 38..46) against an exact weighted-ideal-lattice dynamic program, cross-checked by exhaustive enumeration of all 65,536 subset families on 4 coordinates, and all 6 exact-Z positive-definiteness matrix inequalities for the bisecant spectra (exact Bareiss/Sylvester pivots).
- Repair: the proposed universal non-complementary morphism lower bound is false as stated -- the fixed point of 0->001, 1->100 gives 18 + 6 = 24 < 32 at n = 15 -- and is repaired with the shifted exponent P_w(n) >= 2^max(0, floor((n-j)/k)); the three named automatic sequences (period-doubling, paperfolding, Baum-Sweet) satisfy their requested bounds.

### Pillar 2: 19-level Eisenstein localization and monogenic S_8 field 193c

- Certifies all 41 newform factors across the 19 prime levels 17..193 against the integral Eisenstein quotient: every index product equals (p-1)/gcd(p-1,12), computed independently via signed Manin cocycles, Heilbronn-Merel operators, Fricke involution and exact lattice volumes, and cross-checked by an independent supersingular/Brandt computation (Deuring correspondence, Gross special-value divisibility m_f | h(D)).
- Falsifies the 3-norm gcd_{2,3,5} generalization at p = 157: the septic factor has norm gcd 26 but exact index 13 (the norm at 7 is 1,412,567, and the truncated simultaneous congruence at a_2 = 3 leaves order 13).
- Certifies 193c as a monogenic S_8 octic field: splitting group S_8 (17 Frobenius types below 1500, including an 8-cycle at 3, a 7-cycle at 31 and a transposition at 941), exact field discriminant 28,088,476,877 = 103 * 401 * 680059 with explicit power basis Z[beta], and [O_K : Z[a_2]] = 7 (polynomial discriminant 1,376,335,366,973 = 7^2 * 103 * 401 * 680059). Sturm tests certify the root intervals and the degree-16 Bass determinant factor with its functional equation.

### Pillar 3: Composite Eichler 288-qubit lifts, S_5 x S_7 at p = 157, and 109c twists

- Certifies the forced-square obstruction (Klein four-group orbit gives girth 4 in that lift model for every group) and the nullity-8 distance maxima 6 and 18 over the corrected 12-group census (completing the two omitted group types C_36 and C_2^2 x C_6), each surviving the Tanner girth-6 screen.
- Proves both 288-qubit Eichler lifts (over C_6^2 and C_2 x C_18) satisfy 8 <= d_X, d_Z <= 18 -- all nonzero opposite-kernel words of weight <= 6 are exactly the 144 listed checks -- and exclude every abelian bicycle code under arbitrary qubit permutations (colored-graph automorphism orders 144 nonabelian and 72; check-intersection cubic diagonals 18 vs 24 for the Two-Gross comparison). The first lift additionally admits an explicit nonabelian group-ring bicycle realization.
- Certifies the level-157 normal closures as S_5 x S_7 (prime-degree cycle + transposition arguments, disjoint sign subfields) and confirms all four 109c pure-prime twist hits (-199, -367, -419, -1423) have class number 9, within full inert scans at levels 71, 73, 97, 109, 113.

### Pillar 4: Compact-CFI chiral separation and subdivision restoration

- Certifies exact directed pinning minima on compact K_{4,4}: k*_{0->1} = 4 and k*_{1->0} = 2 (bare, identity and counting 2-WL tests), with all 249,984 ordered triples blind in the 0->1 direction and an explicit induced-path upper-bound argument.
- Restoration: after edge subdivision both directed minima become 2 and 2 (14 reply orbits, exhaustive elimination counts).
- Qualification: four of the seven proposed negative controls (C_4, K_{2,3}, K_{2,4} and the twin-free cube expansion Q_3) admit twin-swap base mixing and therefore fail as negative controls; W_4, K_{3,3}, K_{3,4} genuinely do not mix.
- On the octahedron the antipodal pair (0,40) is asymmetric (209 vs 181/189 color counts), while the global directed minima are both 2.

## Repairs and qualifications established by the independent audit

1. The unshifted universal morphism exponent is false (n = 15 counterexample); the shifted exponent is proved.
2. The 3-norm gcd rule for the Eisenstein index fails at p = 157 (26 vs exact 13).
3. The 193c coefficient-field order Z[a_2] is not maximal (index 7); the field is monogenic via Z[beta].
4. Two group types were omitted from the original nullity-8 census; the corrected 12-group table is certified.
5. The weight-18 witnesses are upper bounds on quantum distance; no equality with any external code distance or decoder performance is claimed.
6. Inclusion-minimality is proved for the nine large-plane arcs; unrestricted global size optimality for those planes is outside this certificate, and no bibliographic priority or currency is asserted.
7. Four compact-CFI negative controls admit mixing; the directed minima 4/2 on K_{4,4} and 2/2 after subdivision are exact within the stated pin conventions.
8. The Singer-cycle comparison range at q = 29 is corrected to 21,054-21,252 (the earlier 21,096-21,228 omitted sample extremes).

See `AUDIT_REPORT.md` for full proofs, exact tables and scope statements.
