# Exact Arithmetic Study: Hadwiger-Nelson Algebraic Unit-Distance Ladder and CFI/Paulus-15 Canonical-Labeling Census

This report summarizes a pure-stdlib, zero-float exact-arithmetic verification of two
independent pillars: (1) algebraic unit-distance graphs in the biquadratic field
Q(sqrt(3), sqrt(11)) with exact rational fractional-chromatic certificates, and
(2) graph canonical labeling adversaries (WL-k, CFI gadgets, and the complete
Paulus SRG(25,12,5,6) census). Every number below is produced by
`verify_hadwiger_nelson_cfi_paulus15.py` using only Python integers and
`fractions.Fraction`; the run records 8/8 checks passed and 8/8 adversarial traps
fired, with byte-identical stdout across three interpreter modes.

## 1. Pillar 1: Exact algebraic unit-distance graphs and the fractional chromatic ladder

### 1.1 Field chromatic ladder in Q(sqrt(3), sqrt(11)) (check C01)

All coordinates live in the exact ring
Q(sqrt(3), sqrt(11)) = {a + b*sqrt(3) + c*sqrt(11) + d*sqrt(33)} with rational
a, b, c, d, so every squared distance is an exact rational combination and every
unit-distance test is an exact equality check.

- Q^2 has chromatic number 2: certified via Woodall 2-adic parity on 6 primitive
  Pythagorean unit vectors (a+b odd, c odd).
- Pure Q(sqrt(3))^2 graphs remain 3-colorable (the Chow/Mann field barrier):
  H_19 (19 vertices, 42 edges), the dual-Eisenstein J_31 (31 vertices, 60 edges),
  and the rotated J_55 = J_31 union R_{(11/14, 5*sqrt(3)/14)}(J_31)
  (55 vertices, 120 edges) are all exactly 3-colorable.
- Adjoining sqrt(11) via the exact Moser rotation (cos = 5/6, sin = sqrt(11)/6)
  and Golomb rotation (cos = sqrt(33)/6, sin = sqrt(3)/6) unlocks chi = 4:
  - M_7 (Moser spindle): 7 vertices, 11 edges, alpha = 2, not 3-colorable, 4-colorable.
  - G_10 (Golomb graph): 10 vertices, 18 edges, alpha = 4, not 3-colorable, 4-colorable.
  - M_36 = M_7 + R_60(M_7): 36 vertices, 114 edges, chi = 4.
  - W_49 = W_7 + R_mos(W_7): 49 vertices, 180 edges = 168 Cartesian W_7 square W_7
    edges plus 12 bonus unit cross-edges, chi = 4.

### 1.2 Two-sided exact rational chi_f ladder exceeding Moser 7/2 (check C02)

Every fractional chromatic number below is certified from both sides: from below
by an exact rational LP dual weight vector whose maximum-weight independent set
(MWIS) has weight exactly 1, and from above by an exact Aut(G)-averaged primal
fractional coloring in which every active set is verified independent and every
vertex is covered to exact weight 1.

| Graph | Vertices | Edges | chi_f (exact) | Decimal |
|---|---|---|---|---|
| G_10 (Golomb) | 10 | 18 | 10/3 | 3.333333 |
| M_7 (Moser spindle) | 7 | 11 | 7/2 | 3.500000 |
| M_36 = M_7 + R_60(M_7) | 36 | 114 | 47/13 | 3.615384 |
| W_49 = W_7 + R_mos(W_7) | 49 | 180 | 11/3 | 3.666666 |

The chain 10/3 < 7/2 < 47/13 < 11/3 is strict, so W_49 beats the Moser spindle
by exactly +1/6. The W_49 certificate uses exact 6-orbit integer dual weights
[3, 2, 4, 6, 5, 6]/54 on orbits (size, degree) = (12,6) -> 1/18, (6,6) -> 1/27,
(12,7) -> 2/27, (6,8) -> 1/9, (12,9) -> 5/54, (1,12) -> 1/9, summing to
198/54 = 11/3 with MWIS = 1, together with a 6-set primal coloring averaged over
the full 24-element Aut(W_49).

Control (trap T01): rotating by the Golomb angle instead gives
W_49_gol = W_7 + R_gol(W_7) with 49 vertices and 168 edges (zero bonus edges),
which collapses to the pure Cartesian product W_7 square W_7 with chi = 3 and
chi_f = 3. The 12 bonus cross-edges are therefore essential.

### 1.3 Moser spindle is the maximum-vertex alpha = 2 unit-distance graph in the plane (check C02)

Every unit-distance graph in R^2 is K_4-free (no four mutually unit-distant points
exist in the plane). An exhaustive zero-float enumeration of all non-isomorphic
8-vertex K_4-free graphs with alpha = 2 (the extremal family for the Ramsey number
R(3,4) = 9) yields exactly 3 graphs, with edge counts 18, 17, 16:

- The E = 18 and E = 17 graphs each contain K_{2,3}, which is not a unit-distance
  graph.
- The E = 16 graph, the complement of the Wagner graph, is K_{2,3}-free, so naive
  K_{2,3} filters do not kill it. It is killed instead by the exact P_4
  midpoint-collision theorem: if a vertex v is adjacent to a path a-b-c-d in its
  neighborhood, unit chords force three consecutive 60-degree turns, so
  angle(a,v,d) = 180 degrees and phi(v) = (phi(a)+phi(d))/2. Two distinct vertices
  sharing a P_4 endpoint pair must then collide. The Wagner complement suffers
  4 such simultaneous midpoint collisions (14, 4, and 4 collision pairs across
  the three graphs), so no 8-vertex alpha = 2 unit-distance graph exists and
  M_7 (7 vertices) is maximal.

### 1.4 Zero-float disk ceiling chi_f(R^2) < 1385648/314159 < 4.410659 < 5 (check C03, trap T03)

Open disks of radius 1/2 centered on the triangular lattice of spacing 2 are
unit-distance-free (intra-disk distance < 1, inter-disk distance > 1), with
density pi/(8*sqrt(3)). Certified rational enclosures pi > 314159/100000 (via a
Machin-formula lower bound) and sqrt(3) < 173206/100000 (since
(173206/100000)^2 > 3) give, for every finite unit-distance graph G in R^2,

  chi_f(G) <= chi_f(R^2) <= 8*sqrt(3)/pi < 1385648/314159 < 4.410659 < 5.

Consequently no Hoffman spectral ratio, Lovasz theta, or Delsarte LP bound can
certify chi >= 5 (forced integrality gap > 0.5893) or chi = 7 (gap > 2.5893);
integer methods such as SAT over large graphs are unavoidable for lower bounds
above 4.

### 1.5 Eisenstein norm-7 hexagonal 7-coloring (check C03, traps T02, T04)

Hexagons of side a = 9/20 (diameter 9/10 < 1) centered on the scaled Eisenstein
lattice, colored by (u - 2v) mod 7 on Z[omega]/(2+omega) (norm N(2+omega) = 7),
achieve minimum same-color Eisenstein norm exactly 7. The separation inequality
is the pure integer fact 81*21 = 1701 > 1444 = 38^2, certifying chi(R^2) <= 7.
Congruence laws (u^2+uv+v^2 mod 3 is always in {0,1}; even norms are divisible
by 4) prove Eisenstein norms 5 and 6 are impossible: representable norms up to
10 are exactly [1, 3, 4, 7, 9]. Trap T02 records that even the 55-vertex
Q(sqrt(3))^2 graph J_55 remains 3-colorable, so the field barrier is genuine.

## 2. Pillar 2: Canonical labeling, WL-k, CFI gadgets, and the Paulus-15 census

### 2.1 L_2(4) and Shrikhande as compact CFI(K_4) (check C04, trap T05)

Exact individualization-refinement (IR) canonicalization proves the 4x4 rook
graph L_2(4) is isomorphic to the untwisted compact CFI_0(K_4) (16 vertices,
6-regular, |Aut| = 1152, 8 copies of K_4, 2033 IR nodes, depth 5) and the
Shrikhande graph SRG(16,6,2,2) is isomorphic to the twisted compact CFI_1(K_4)
(16 vertices, 6-regular, |Aut| = 192, 0 copies of K_4, 305 IR nodes, depth 3).
2-WL is completely blind to the pair (identical signatures), while 3-WL splits
them (1 round / 15 triple classes vs 3 rounds / 31 triple classes), so the exact
WL distinguishing dimension is 3.

### 2.2 Compact CFI(K_5) defeats both 2-WL and 3-WL (check C05, trap T07)

On 40 vertices (16-regular, |Aut(CFI_0(K_5))| = 2^6 * 5! = 7680), the untwisted
and twisted compact CFI(K_5) graphs are non-isomorphic (64 vs 0 cross-gadget
K_5 cliques), 2-WL blind (5 pair classes), and 3-WL blind: explicit even-parity
4-pebble gauge-shift bijections are verified across all 10/10 edge targets
{p,q} of K_5 (7800 vertex-pair checks), so the exact WL dimension is 4.
Identical 1-WL cell-size profiles across 0, 1, 2, 3 gadget individualizations
([40] -> [1,1,6,16,16] -> [1^4,3^4,6^4] -> [1^12,2^14]) enforce IR depth exactly 4.

### 2.3 Complete census of all 15 Paulus SRG(25,12,5,6) graphs (checks C06, C07, traps T05, T06, T08)

All 15 non-isomorphic Paulus SRG(25,12,5,6) graphs are constructed from scratch
across all 4 regular two-graphs on 26 vertices: Paley(25) contributes 1, the
non-cyclic Latin square L_3(5) contributes 4, the cyclic STS(13) contributes 2,
and the Pasch-switched non-cyclic STS(13) contributes 8 (1+4+2+8 = 15). Every
candidate and its complement is verified to be an SRG(25,12,5,6) and
canonicalized exactly.

- Exact |Aut| histogram: {600: 1, 72: 2, 6: 4, 3: 2, 2: 4, 1: 2}; IR node counts
  range over [346, 1046].
- All 15 graphs share a single identical 2-WL signature, including 2 completely
  asymmetric (|Aut| = 1) SRGs (the non-cyclic STS(13) descent and its complement,
  K_4 = 89) that 2-WL cannot distinguish from Paley(25) with |Aut| = 600.
- 1-individualization 1-WL collapses all 15 graphs to one identical
  [1, 12, 12] quotient, and even full per-vertex (N(v), non-N(v)) triangle-degree
  spectra collapse the 15 graphs to 13 buckets, colliding on two non-isomorphic
  complement pairs: (CycSTS13, CycSTS13_c) with |Aut| = 3, K_4 = 90 and
  (NonCycSTS13, NonCycSTS13_c) with |Aut| = 1, K_4 = 89.

### 2.4 Cross-study symmetry and IR comparison (check C08)

- Bunkbed H_22 minimal counterexample (22 vertices, 49 edges): 1-WL immediately
  discretizes to 22 singleton cells; |Aut| = 1 with a single IR node at depth 0.
  This contrasts with the asymmetric Paulus SRGs, which also have |Aut| = 1 but
  require 370 IR nodes at depth 3: asymmetry alone does not imply easy
  canonicalization.
- Diwan obstructions: |Aut(K_7 - e)| = 240 (413 IR nodes) and
  |Aut(K_5 join Kbar_3)| = 720 (1240 IR nodes).
- UDG fleet abstract-vs-Euclidean symmetry excess: on all four unit-distance
  graphs the 1-WL orbits equal the exact Aut orbits, but combinatorial
  automorphisms strictly exceed Euclidean isometries: M_7 has |Aut| = 8 vs
  |Isom| = 2 (4x excess), G_10 is rigid (|Aut| = |Isom| = 6), M_36 has
  |Aut| = 4 (7 IR nodes), and W_49 has |Aut| = 24 (43 IR nodes, depth 3) vs the
  Euclidean D_6 of order 12 (2x excess), merging 8 geometric D_6 orbits into the
  exact 6 LP orbits used by the fractional certificate.

## 3. Reproduction

Run the verifier in all three modes from the study directory; all runs exit 0
with empty stderr and byte-identical stdout:

```bash
python3 -I -B verify_hadwiger_nelson_cfi_paulus15.py
python3 -I -O -B verify_hadwiger_nelson_cfi_paulus15.py
python3 -I -B -W error verify_hadwiger_nelson_cfi_paulus15.py
```

Each run regenerates `hadwiger_nelson_cfi_paulus15_results.json` deterministically
and prints the summary `CHECKS: 8/8 PASS | TRAPS: 8/8 FIRED`. See `README.md` for
the recorded stdout SHA-256 and file manifest.
