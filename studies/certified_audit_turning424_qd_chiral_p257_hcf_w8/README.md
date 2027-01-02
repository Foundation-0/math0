# Independent Zero-Shared-Code Mathematical Proof Audit

This directory contains a standalone, standard-library-only Python verifier that independently re-derives and certifies (or refutes) a combined package of mathematical claims across eleven pillars. The audit uses zero shared code with the original sources: only three claim sheets were used as mathematical input, and all certificates embedded in the verifier were generated independently.

Several statements in the combined package are false as written. The conflicting claims about the level-257 Hecke ring are settled by a principal generator. The claimed graph at (17, 5) fails an explicit isomorphism test. The sharp turning estimate and the general chiral ceiling remain open in this audit. Failure to certify either statement is not a counterexample to it.

## Pillar-by-Pillar Disposition Table

| Pillar | Disposition | Independent result |
|---|---|---|
| Turning estimate | Partial | Base 4.24 through n = 439,375; base 4.46 for all sizes by a new closed cover; 142,138 leaves also passing 4.24 |
| Extremal fibers | Partial | Two dual obstructions; five extreme vertices including the origin; one extra midpoint; 400 central corners and the center. The remaining central interior is unresolved |
| General position | Certified witnesses | 4374 at nine points and 23865 at ten. Optimality is unproved |
| Chiral lifts | Restricted | Cube uniqueness in its family and gap two at the complete bipartite example under the stated convention. General cubic case unresolved |
| Two-prime vanishing | Certified in stated search | First inert fundamental pair at -5947, cyclic group of order eight |
| Single and stacked operators | Repaired | Smith numbers agree. Nonprincipality and failure of the Gorenstein property are refuted |
| Integral signs | Repaired | Quadratic law includes the local factor. Positive vanishing holds. Rank statements are analytic |
| Class field | Certified finite comparison | All 21 primes through 73, including stabilization at two. An unrestricted congruence is unproved |
| Symmetric groups | Certified examples | Degrees 1 through 15. Maximal power order at 379, explicit larger orders at 317 and 337 |
| Weight eight | Certified replacement | Exact [[144, 14, 14]], score 343/18 and six secondary witnesses |
| Eichler lifts | Repaired | Cayley prism base, three nontransitive directed first blocks. At (17, 5) a free involution replaces the alleged order-four action |

## Independence and Limits

Only the three claim sheets were used as original mathematical input. No permitted separate witness tables were present. In particular the original code supports, decoder blueprints, fan cells, knot data and general-position coordinates were unavailable under the input restriction. All certificates embedded in the accompanying verifier were generated independently. Reproducing an existence claim with a new witness does not authenticate an omitted object, a search history or a priority claim. The arity and graph conventions are specified in the verifier because the sheets did not define them. No external searches were used. The original division into geometric regimes, the quoted flooring-subset count, the reported live path runs and the historical claims of being first cannot be reconstructed uniquely from these inputs.

## Reproduction Receipt

The public program is `verify_certified_audit_turning424_qd_chiral_p257_hcf_w8.py`. It needs only the Python standard library. The last search uses six local worker processes. A successful exit means that the independent numerical certificates and counterexamples passed. It does not accept the original package.

| Interpreter options | Exit | Stdout bytes | Stderr bytes |
|---|---:|---:|---:|
| `-I -B` | 0 | 4911 | 0 |
| `-I -O -B` | 0 | 4911 | 0 |
| `-I -B -W error` | 0 | 4911 | 0 |

All three outputs compare byte for byte. Shared stdout SHA-256 is `5143871c0b43bf0fa5740d2337a37ad2c5b160888287b7d23c9a1c1f12fe688e`. Source SHA-256 is `c7bbf0f80d61e218b5b743e22e5637bda6d42a91d5ef3030eebfee3169c01ff3`.

Run from the repository root:

```bash
python3 -I -B studies/certified_audit_turning424_qd_chiral_p257_hcf_w8/verify_certified_audit_turning424_qd_chiral_p257_hcf_w8.py
python3 -I -O -B studies/certified_audit_turning424_qd_chiral_p257_hcf_w8/verify_certified_audit_turning424_qd_chiral_p257_hcf_w8.py
python3 -I -B -W error studies/certified_audit_turning424_qd_chiral_p257_hcf_w8/verify_certified_audit_turning424_qd_chiral_p257_hcf_w8.py
```

## Detailed Findings by Pillar

### 1. Turning Codes (Exponential Lower Bounds)

**Elementary range.** Reversal bijects left paths with right paths. A left path always exists: start at a hull vertex and at each step choose a point such that the new directed edge has every other unvisited point to its left. General position gives strict inequalities. The proposed all-size inequality holds for every 3 <= n <= 439,375. Indeed AM-GM gives n! <= ((n+1)/2)^n, so it suffices that (n+1)^(n-370000) <= (212/25)^n. For positive powers use n+1 < 2^19 and 19(n-370000) <= 3n. The arithmetic comparisons 424 < 425 and 106^3 < 108 * 25^3 hold. The first size beyond this elementary argument is 439,376.

**Orbit and coverage controls.** Sorting cube coordinates and replacing the sorted tuple by its reversed complement when the median exceeds one half gives the stated closed region. Two literal counts need correction: on the five-level grid the 125 points belong to 19 orbits (not the claimed count), and the closed region contains 22 representatives counting ties. The strict interior grid at spacing 1/32 has sum_{b=1}^{15} (b-1)(31-b) = 2135 points. One obtains 2480 by requiring 0 < a < b < c <= 32, b <= 16, in units of 1/32; the latter includes (1,16,32)/32 on two boundary faces. These corrections alone do not falsify a covering. No list of the claimed 56 tetrahedra, 944 flows, 791 root cells, or subdivisions is present in the allowed inputs.

**Independent all-size replacement (base 4.46).** A new unconditional estimate for every general-position set uses a different subdivision: f_S(L^(n-2)) = f_S(R^(n-2)) >= n! * (50/223)^n * (n+1)^(-370000). The base is 4.46. The proof uses the classical six-sector equipartition theorem for a continuous planar mass, a complete cover by 146 root simplices with 3199 knots and 184,834 leaves, and explicit rounding-loss accounting. The leaf histogram is: 142,138 at 4.24, 21,365 additional at 4.30, 19,495 additional at 4.40, and 1,836 additional at 4.46. Counts refer to leaves, not volume.

**Small point sets.** Two new integer-coordinate witnesses give path counts 4374 (nine points) and 23865 (ten points). The intervals (16338, 16339)/10000 and (16527, 16528)/10000 for (n!/f)^(1/n) follow by integer powers. The latter exceeds pi/2 + 2/25 using pi < 22/7. Witnesses upper-bound the minimum path count and lower-bound the worst inverse base. No exhaustive optimality or historical priority follows.

**Unresolved.** The full central vertex statement (the intervening ten-dimensional product of two hypersimplices between the 400 corners and the center) remains open. Concavity of the bucket entropy H prevents inferring a maximum at the corners. The unrestricted all-n 4.24 central interior also remained unresolved because the full cell specification was omitted from the summary sheet.

### 2. Uncolored CFI Graphs (Chiral Lifts)

**Convention.** A finite simple connected regular graph B of degree d >= 3. Replace each vertex u by all even binary assignments on incident edges. Copies over adjacent endpoints are adjacent just when the endpoint bits sum to the edge twist in the binary field. Use twist zero or one twisted edge. Use C^3 with ordered constants (pair refinement with the full multiset of paired colors through each intermediate vertex). The directional minimum is the fewest constants selected in the first lift for which no response in the second is equivalent.

**Cube (Q_3) uniqueness.** For the dimension-four cube the common-neighbor ranges within a fiber are {0, 8} and across fibers {0, 4}. Identifying complementary words in the four-cube leaves eight representatives 0 through 7, with opposite parity precisely characterizing adjacency. This quotient is K_{4,4} and also has twins. The verifier checks the named generalized Petersen and incidence graphs, both Heawood ranks over the binary field, and recovers fibers on all five prisms and ladders.

**K_{4,4} gap two.** Both directional minima are two for the cube. In K_{4,4}, using second entries (1, 7, 8, 32, 33) gives stable pair color counts (101, 35, 101, 80, 80) versus (101, 35, 140, 80, 80). The odd-to-even minimum is two. For the matching lower bound, label the four rows on either side by binary two-vectors. Even words of length four are exactly affine functions on these vectors. Of at most three marks, differences on a repeatedly marked side span dimension at most two, leaving a K_{3,3} minor. Hence the minima are four and two, giving gap two.

**Unresolved.** The arbitrary connected regular ceiling and its uniqueness clause remain unproved for general cubic bases. Automorphism invariance alone does not imply definability with three variables. This report certifies the cube uniqueness among hypercubes, the named finite tests, and the directional results under the stated definitions.

### 3. Two-Prime Redei-8 Vanishing

For fundamental discriminant D coprime to prime level p, define v(D) as the character-weighted sum of modular symbols. "Inert" means (D/p) = -1. "First" refers to increasing absolute discriminant within these restrictions.

At level 97, among 388 inert fundamental cases with exactly two distinct rational prime factors through 5947, the only hit is -19 * 313 = -5947. There are two prime discriminants, so the genus theorem gives 2-rank one. Order eight forces the class group to be cyclic of order eight. Thus the first inert two-prime vanishing occurs at D = -5947 with cyclic class group of order 8.

There are zero hits among 224 inert negative fundamental cases below 1500 at level 97 and 100 below 600 at level 193.

### 4. Quantum Codes and Degree-Two Isogeny Graphs (Weight Eight)

**Independent replacement witnesses.** The sheet supplies no supports, edge labels or logical words. The supports and lifts below were found afresh and certify existence. For a group of size m, form binary matrices with row i supported on A(i) = {ai : a in S} and B(i) = {ib : b in T}. Set H_X = [A B] and H_Z = [B^t A^t]. Left and right actions commute, so H_X H_Z^t = AB + BA = 0.

**Exact [[144, 14, 14]] code.** For the group C_12 x C_6 with S = {0, 16, 40, 17} and T = {0, 13, 47, 18}, the verifier checks all row pairings, computes both binary ranks, and sets k = 2m - rk(H_X) - rk(H_Z). A lower-bound proof by exhaustive search (2,413,539 search nodes) yields the exact parameters [[144, 14, 14]] with BPT ratio kd^2/n = 343/18. Six secondary weight-8 witnesses on other order-72 groups give [[144, 16, 12]] (score 16) and [[144, 12, 12]] (score 12).

| Group | n | k | d_X = d_Z | kd^2/n | Six-cycles per sector |
|---|---:|---:|---:|---:|---:|
| C_12 x C_6 | 144 | 14 | 14 | 343/18 | 2040 |
| C_12 x C_6 | 144 | 16 | 12 | 16 | 1704 |
| C_6^2 x C_2 | 144 | 16 | 12 | 16 | 1728 |
| C_18 x C_4 | 144 | 16 | 12 | 16 | 1944 |
| Q_8 x C_3^2 | 144 | 12 | 12 | 12 | 2064 |
| D_4 x C_3^2 | 144 | 12 | 12 | 12 | 1752 |
| SL_2(3) x C_3 | 144 | 12 | 12 | 12 | 1740 |

The interval 10 <= d <= 14 alone gives 175/18 <= kd^2/n <= 343/18. The new example attains the upper endpoint by exhaustive proof.

**Eichler lift refutation at (17, 5).** Using the customary supersingular model for the degree-two Brandt graph at discriminant p with cyclic level N: at (19, 3) the base is Cayley on C_3 x C_2. At (17, 5) the sorted neighbors in vertex order are 256, 347, 037, 124, 135, 046, 057, 126. Vertices 0, 5, 6 form a triangle, incompatible with a cube. Enumeration of all 8! relabelings gives exactly four automorphisms, all squaring to the identity. This refutes the claimed free order-four action. The permutation (0 1)(2 7)(3 6)(4 5) gives a free involution and repairs the construction.

### 5. Hecke Operators and Quadratic Periods (Integral Signs)

**Missing local factor repaired.** For p in {157, 181, 193, 229} put m = (p-1)/12 = 13, 15, 16, 19. Let H be compact integral homology and j denote conjugation. The computation proves (1 +/- j)H = H^+/- and H^+/- / sum_{l <= (p+1)/6} (T_l - l - 1)H^+/- is isomorphic to Z/m. The corrected minus formula for D = -t < -4 is phi^-(v(D)) = ((1 - chi_D(p))/2) * h(D)^2 mod m. The local factor (1 - chi_D(p))/2 was missing from the original claim. Positive vanishing holds. Rank statements are analytic (even analytic order at least two, giving at least fourteen in the product over seven embeddings); no algebraic rank bound of fourteen follows.

### 6. Level 257: Local Structure and Class Field

**Nonprincipality refuted; Gorenstein property confirmed.** Put J_l = T_l - (l+1). The two Fricke dimensions are 7 and 14. The element gamma = J_7 + J_2 belongs to the Eisenstein ideal I and its multiplication matrix has determinant of absolute value 12,259,617,971,264 with 2-part 64. Inclusion and equality of local indices prove equality over the 2-adics. The nonprincipality claim is false: the ideal is principal.

**Gorenstein property confirmed.** Set m = 2R + I. Direct lattice products give I/mI of order two and m/m^2 of order four with two binary factors. The localized order is finite flat over the 2-adics after completion, with two a regular parameter. The Artin socle criterion and lifting along a regular parameter give the Gorenstein property. The claim of failure of the Gorenstein property is refuted. Embedding dimension two and Krull dimension one are different here.

**Smith numbers agree.** On both sign quotients the single-operator Smith factors after removing odd parts agree with the claimed values. Stacking two and three gives [64] and adding through thirteen preserves it.

**Class field: 21/21 prime comparisons through 73.** The quotient by (2, a_3, a_7) has additive group of order eight with exponent two, isomorphic to the product of the binary and four-element fields. The real quadratic field Q(sqrt(257)) has class number three (Minkowski bound less than nine; the element (15 + sqrt(257))/2 has norm -8). By class field theory, conjugation inverts the class group, giving the dihedral group of order six. All 21 prime comparisons through 73 succeed, including stabilization at two.

| Behavior | Primes | Residue |
|---|---|---|
| Stabilized | 2 | w^2 |
| Inert | 3, 5, 7, 19, 37, 41, 43, 47, 53, 71 | 0 |
| Principal split | 61, 67 | 0 |
| Other split | 11, 13, 17, 23, 29, 31, 59, 73 | 1 |

An unrestricted all-primes congruence is unproved.

### 7. Symmetric Hecke Towers (Degrees 1 Through 15)

For degrees one through fifteen the levels used in order are 11, 23, 41, 47, 59, 83, 101, 193, 149, 131, 179, 167, 379, 257, 317, with a second degree-fifteen example at 337. For each prime of factorization, cycle types are computed by successive gcds with X^(q^j) - X. A full cycle proves irreducibility. An isolated two-cycle with all remaining cycles odd yields a transposition by an odd power, giving the full symmetric group.

| Level | Degree | Full cycle | One fixed point | Isolated two-cycle |
|---|---:|---:|---:|---:|
| 179 | 11 | 61 | 3 | 19 |
| 167 | 12 | 5 | 11 | 13 |
| 379 | 13 | 7 | 2 | 53 |
| 257 | 14 | 79 | 97 | 53 |
| 317 | 15 | 127 | 43 | 59 |
| 337 | 15 | 19 | 83 | 17 |

**Maximal power order at 379 (degree 13).** The discriminant at 379 is 12,488,759,915,496,711,757 = 59 * 317 * 421 * 278,329 * 5,698,591. Trial division proves every factor prime. The square of the index divides that squarefree integer, proving the power order maximal (monogenic).

**Explicit index obstructions at 317 and 337 (degree 15).** The discriminants are 2,189,300,399,639,089,355,666,737,502,827,040,768 (at 317) and 1,213,979,222,450,903,533,591,976,189,586,176 (at 337). In both cases the power order is strictly smaller than the ring of integers. For a root a put g = (f - f(1))/(X - 1), h = (g - g(1))/(X - 1) and b = g(a)/2. The verifier checks 4 | f(1) and 2 | g(1). Then b^2 = (g(1)/2)b - (f(1)/4)h(a), so b is integral by transitivity and lies outside the power order because g is monic of degree fourteen. This refutes monogenicity by this generator. An unrelated power basis for either degree-fifteen field is undecided.

## Explicit Counterexamples and Unresolved Items

**Counterexamples (claims refuted):**
1. Level-257 Hecke ring nonprincipality: refuted by the principal generator gamma = J_7 + J_2 with determinant 2-part 64.
2. Level-257 Gorenstein property failure: refuted by the Artin socle criterion with two a regular parameter.
3. Claimed graph at (17, 5) as a cube with free order-four action: refuted by triangle {0, 5, 6} and exactly four involutory automorphisms; repaired by the free involution (0 1)(2 7)(3 6)(4 5).
4. Integral sign quadratic law missing the local factor (1 - chi_D(p))/2: repaired.
5. Degree-15 monogenicity at levels 317 and 337: refuted by explicit integral elements outside the power order.
6. Literal exhaustiveness of "all 3 non-abelian groups of order 72": the dihedral group of a 36-gon has order 72 with an element of order 36; the three named nonabelian groups have maximum element order 12.

**Unresolved items (not certified either way):**
1. The sharp turning estimate 4.24 for all n: the unrestricted central interior remains open because the full cell specification was omitted from the summary sheet.
2. The general cubic chiral ceiling and its uniqueness clause for arbitrary connected regular bases.
3. Optimality of the general-position witnesses 4374 and 23865.
4. An unrestricted all-primes class-field congruence at level 257.
5. An algebraic (as opposed to analytic) rank bound of fourteen for positive discriminant twists.
6. Whether an unrelated power basis exists for the degree-fifteen fields at 317 and 337.
