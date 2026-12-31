# Prior-art ledger: hypergraph Turán densities, inducibility and K4 Ramsey multiplicity

Literature comparison as of 30 December 2026. Historical values below follow the cited papers. A reported certificate or formalization is a source claim unless explicitly rechecked. No priority claim is made for any of these sixteen bounds.

## Recent comparisons

1. **π(C5^(3)) = 2√3−3 is now claimed solved.**

   - Graham, Hexagon preprint 2611.00770, Nov 2026, unreviewed and AI-generated.
   - Dvořák–Lidický–Pfender–Volec [§5.3](https://arxiv.org/pdf/2612.00820) check rational certificates externally. Their Lean theorems take eight flag computations as hypotheses. One certificate is Graham’s.

2. **π(K4^(3)) < 0.557789** has an exact, Lean-verified certificate at n=7: Jeong–Park–Im–Lee–Yang, arXiv 2609.27495.

3. [Lidický–Volec, Table 2 and §4.4](https://arxiv.org/pdf/2610.33850) report 0.557522 for the tetrahedron and 0.286504 for the tetrahedron minus an edge. They describe a dual verifier using MPFI and MPFR interval arithmetic.

4. [Balogh–Lidický–Pfender–Volec](https://hexagonmath.org/2612.00285v2) and [Jeong–Park–Yang](https://hexagonmath.org/2612.01018v1) each claim the exact K4-minus density 2/7 with Lean formalizations. These are preliminary December 2026 preprints.

All sixteen results are N0 at the level of the extremal theorem or displayed literature benchmark. Rounded comparisons alone cannot establish exact domination of every rational endpoint. No claim of prior publication of the same matrices, flag orders or exact fractions is intended.

## 1. π(K4^(3)), complete 3-graph on 4 vertices

| Bound | Value | Source | Order | Arithmetic |
|---|---|---|---|---|
| Lower | 5/9 | Turán's construction (conjecture 1941) | - | exact |
| Upper | (3+√17)/12 ≈ 0.593592 | Chung–Lu 1999, JCTA 87:381–389 | - | analytic (quoted by Jeong et al.; second-hand) |
| Upper | 0.561666 | Razborov 2010, SIAM J. Discrete Math. 24(3):946–963 | n=6, "964 nonisomorphic 3-graphs on 6 vertices" | **float**: "did not feel motivated enough … to convert this floating-point computation into a rigorous mathematical proof" |
| Upper | 0.561666 | Baber–Talbot 2011, CPC 20:161–171 (arXiv 1004.3733) | n not stated | **exact**: rational PSD matrices checked "using only integer operations" |
| Upper | 0.561666 | Falgas-Ravry–Vaughan 2013, CPC 22:21–54 (arXiv 1110.1623) | not stated | rational Flagmatic certificate |
| Upper | 0.5615 | Baber, arXiv 1201.3587 | order 6, vertex-coloured, with regularity constraints | exactness not explicit |
| Upper | 0.55733 | Fujisawa–Kiem–Pokutta–Spiegel, private communication cited by Lidický–Volec | - | NOT VERIFIABLE |
| Upper | 0.557808, then 14993367693127837/26880000000000000 < 0.557789 | Jeong–Park–Im–Lee–Yang 2026, arXiv 2609.27495 v1/v2 | n=7 with degree-stationarity | **exact + Lean 4** |
| Upper | 0.557522 | Lidický–Volec 2026, arXiv 2610.33850 | ℓ=7 | numerical, see interval verifier in §4.4 |

## 2. π(K4^(3)-), three edges on four vertices

| Bound | Value | Source | Order | Arithmetic |
|---|---|---|---|---|
| Lower | 2/7 | Frankl–Füredi 1984, Discrete Math. 50:323–328, iterated blow-up of the 6-vertex 10-edge 3-graph | - | exact |
| Upper | 1/3; 1/3−10⁻¹⁰; 1/3−0.45305·10⁻⁵; 0.3291 | de Caen; Matthias; Mubayi; Markström–Talbot (quoted by Razborov) | - | - |
| Upper | 0.2978 | Razborov 2010 | n=6, 106 admissible 3-graphs | float |
| Upper | 0.2871 | Baber–Talbot 2011 | n=7 | **exact**: "verified without any floating point operations" |
| Upper | 0.286889 | Falgas-Ravry–Vaughan 2013, Prop. 16 | not stated in text | rational |
| Upper | 0.286504 | Lidický–Volec 2026 | ℓ=8 | numerical, see §4.4 |
| Equality claimed | 2/7 | preliminary Hexagon 2612.00285v2 and 2612.01018v1 | - | see recent comparisons |

Glebov–Král'–Volec (arXiv 1303.7372) prove a uniform-density statement with threshold 1/4. It is not a bound on π(K4^-). Their certificate uses 7-vertex flags and was rounded exactly.

## 3. Tight 5-cycle C5^(3) = {123, 234, 345, 451, 512}

| Bound | Value | Source | Order | Arithmetic |
|---|---|---|---|---|
| Lower | 2√3−3 ≈ 0.464102 | Mubayi–Rödl 2002, JCTA 100:136–152 | - | analytic |
| Upper | 2−√2 | Mubayi–Rödl 2002 | - | analytic |
| Upper | 0.4683 | Razborov 2010 | n=6, "835 admissible 3-graphs" | float |
| Upper | 0.468287 | Falgas-Ravry–Vaughan 2013 | - | rational Flagmatic |
| Numerical estimates | 0.46828664 (plain) and 0.46533205 (K4 constraints) | Dvořák–Lidický–Pfender–Volec 2026, §5.3 | n=6 | no exact optimality claim |
| Upper | 0.465031 | Lidický–Volec 2026 | n=7 plain CSDP | numerical |
| Equality claimed | 2√3−3 | [Graham](https://hexagonmath.org/2611.00770v1) and Dvořák–Lidický–Pfender–Volec, arXiv 2612.00820 | - | Graham uses compiled Lean checks. The second paper checks eight computations outside Lean. |

Related results:

- Kamčev–Letzter–Pokrovskiy (IMRN 2024): 2√3−3 for long cycles C_ℓ with 3∤ℓ.
- Bodnár–León–Liu–Pikhurko (arXiv 2506.03223): 2√3−3 for the pair {K4, C5} and for C_ℓ with ℓ ≥ 7, 3∤ℓ.

The extremal construction is: V = A ∪ B with |A| ≈ (3−√3)/2·n, all AAB triples, iterated inside B.

## 4. C5^(3)- (tight 5-cycle minus an edge)

| Result | Source | Arithmetic |
|---|---|---|
| π(C5^-) = 1/4 and the extension to all ℓ ≥ 5 with 3∤ℓ | Lidický–Mattes–Pfender, arXiv 2409.14257, Thms 4–5 | flag algebras, certificates at lidicky.name/pub/c5-/ |
| π(C_ℓ^-) = 1/4 for all ℓ ≥ 5, 3∤ℓ | Bodnár–León–Liu–Pikhurko, arXiv 2412.21011 | rationalised certificates with a self-contained verifier |
| large ℓ | Balogh–Luo, Combinatorica 44 (2024) | - |

Construction: the iterated balanced blow-up of a single edge, with density 1/4.

## 5. Generalised triangle F5 = {123, 124, 345}

- **π(F5) = 2/9.** Bollobás 1974 proved it for the cancellative family {K4^-, F5}. Frankl–Füredi 1983 (Combinatorica 3:341–349) proved ex(n, F5) = |S(n)| for n ≥ 3000. Reported by Baber–Talbot arXiv 1110.4287 and the Balogh–Clemen–Lidický survey, arXiv 2108.10406.
- Whether an earlier order-six flag certificate exists remains open in this comparison.

## 6. Fano plane

π(Fano) = 3/4: de Caen–Füredi 2000 (JCTB 78:274–276); Füredi–Simonovits 2005; Keevash–Sudakov 2005; Bellmann–Reiher for all n.

Fano is outside the suite. In the direct model enumeration here, at least seven vertices are needed to see a forbidden copy. The 30 labelled Fano planes on seven vertices each occur in 1/128 of labelled 3-graphs. A union bound leaves at least (1−30/128)·2³⁵/7! isomorphism classes, over five million.

## 7. Ramsey multiplicity c(K4)

| Side | Value | Source | Arithmetic |
|---|---|---|---|
| upper | < 0.030304 | Thomason 1989 as reported by Parczyk et al. | construction |
| upper | 3769/124416 ≈ 0.0302935 | Thomason 1997 core M4⊗K4⊗G18 as evaluated by Even-Zohar–Linial | unperturbed core. Parczyk et al. report <0.030291 for 1997. These values differ. |
| upper | 1411/46592 ≈ 0.03028417 | Even-Zohar–Linial 2015, Graphs Combin. 31:1367–1380 | exact |
| upper | 4551721·2⁻²⁴·3⁻² < 0.030145 | Parczyk–Pokutta–Spiegel–Szabó, FoCM 25 (2025), arXiv 2206.04036 (768-vertex Cayley graph blow-up) | exact |
| upper | 10486266368/768⁴ | McKay, reported in the [end note to arXiv 2206.04036v3](https://arxiv.org/pdf/2206.04036v3) | personal communication. [Later reports](https://leapsinbounds.org/constants/ramsey-multiplicity-4/) improve this further. |
| lower | 1/46 | Giraud 1979 | - |
| lower | > 1/35 | Sperfeld, arXiv 1106.1030 | - |
| lower | 204603019/7112448000 > 0.0287 | Nieß, arXiv 1207.4714 | exact rational |
| lower | about 0.0294343 | historical Flagmatic benchmark quoted by Grzesik et al. §5 | exact endpoint not checked |
| lower | 1/33.77 ≈ 0.0296 | Grzesik–Lee–Lidický–Volec, arXiv 2012.02057, 9-vertex subgraph densities | exact certificate status not established here |

Construction conventions (Even-Zohar–Linial) are those used in `certificates/G05_*`, `G06_*`:

- ⊗ is the XOR product: (g,h)~(g',h') iff exactly one of g~g', h~h'.
- ⊙ is composition: (g,h)~(g',h') iff g~g', or g=g' and h~h'.
- G18 = (K3⊗K3)⊙K2.
- Blow-up parts are independent, so they are blue cliques.

## 8. Classical graph controls

- Mantel 1907: π(K3) = 1/2.
- Turán 1941: π(K4) = 2/3.
- Goodman 1959 (Amer. Math. Monthly 66:778–783): c(K3) = m(K3) = 1/4.
- Maximum C5 density in triangle-free graphs = 24/625. Grzesik 2012 (arXiv 1102.0962, l=5) and Hatami–Hladký–Král'–Norine–Razborov 2013 (arXiv 1102.1634, 5-vertex graphs) gave hand-checkable flag proofs. The result was formalised in Lean in 2026 (arXiv 2607.23500).

## 9. Falgas-Ravry–Vaughan results used as comparisons

**arXiv 1110.1623 (CPC 2013), rational Flagmatic certificates:**

- Exact: π(K4^-, C5, F3,2) = 12/49; π(K4^-, F3,2) = 5/18; π(J4, F3,2) = π(J5, F3,2) = 3/8; π(F3,2, induced K4^-) = 3/8; π(K5, 5-set spanning 8 edges) = 3/4.
- Bounds: π(K4^-, C5) < 0.251073; π(K4) < 0.561666; π(J4) ≤ 0.504081; π(K4^-) ≤ 0.286889; π(C5) ≤ 0.468287; π(K4, J4) < 0.479371.

**arXiv 1201.4326 (EJC 19(3) P40, 2012), "Turán H-densities for 3-graphs":**

- π_{4.2}(∅) = 3/4 (exact).
- 16/27 ≤ π_{K4^-}(∅) < 0.651912.
- π_{K4^-}(K4) = 16/27 (Turán's construction).
- π_{4.2}(K4^-) ∈ (0.558139, 0.558378), conjectured 24/43.
- π_{4.2}(C5) ∈ [4/7, 0.583852).
- π_{K4^-}(C5) ∈ (0.423570, 0.423592).

The bounds in these lists alone do not establish a minimum required flag order.

## 10. Examples of prior certificates and preprints

| Target | Certificate |
|---|---|
| K4^(3) | Baber–Talbot (integer-verified, 0.561666); Flagmatic (rational, 0.561666); Jeong et al. 2026 (exact n=7 + Lean, < 0.557789) |
| K4^- | Baber–Talbot (exact, 0.2871, n=7), Flagmatic (rational, 0.286889), December preprints claiming 2/7 as above |
| C5^(3) | Flagmatic (rational, 0.468287), Graham and Dvořák–Lidický–Pfender–Volec (2√3−3, see §3 for scope) |
| C5^- | Bodnár–León–Liu–Pikhurko (rationalised, 1/4) |
