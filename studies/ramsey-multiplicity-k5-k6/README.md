# Balanced signed 4-cube bounds for the Ramsey multiplicities of $K_5$ and $K_6$

**Status.** The rational witnesses and their exact values (`bound5*`, `bound6*`), the derivative sign changes (`stationary5`, `stationary6`) and the finite orbit-histogram audit (`check5`, `check6`) are formally verified by the Lean 4.36.0 kernel, with zero axioms, and are re-run by [CI](../../.github/workflows/ramsey-multiplicity-k5-k6-ci.yml) together with an exact Python verifier. The improvements are shorter-convergent refinements of the *same* univariate polynomials as the existing signed-split constructions, not a new skeleton. The argument in "Why balanced refinements stop at the two-part sign split" is an **unrefereed written argument, not formalised**, and its machine-checked part is limited to the integer inequalities listed there. Not peer reviewed. Both unrestricted Ramsey multiplicity constants $c_5$ and $c_6$ remain open.

Refining the rational cut weights inside the 512-part ($K_5$) and 2048-part ($K_6$) balanced signed 4-cube step graphons gives exact rational values below the catalogue rows `[Kaw2026-89b]` ($K_5$) and `[NW2026-89c]` ($K_6$) by about $2.5 \times 10^{-18}$ and $4.5 \times 10^{-22}$ (see [Sources](#sources)), and brackets a stationary point of each polynomial in an interval of width $< 5 \times 10^{-11}$. Because those improvements evaluate the same univariate polynomials at closer continued-fraction convergents, the numerical gain by itself is only a sharper rational snapshot. The accompanying written argument, which is conditional (see below), explains why no balanced refinement of the stated kind should go below the minimum of these polynomials.

## Construction and exact polynomials

For $n \in \{5, 6\}$ with $L = 2^{n-3} \in \{4, 8\}$, index $32 L^2$ equal-weight blocks by $(u, v, w, a) \in \mathbb{F}_2^{n-3} \times \mathbb{F}_2^4 \times \mathbb{F}_2^{n-3} \times \mathbb{F}_2$ ($512$ parts for $K_5$, $2048$ parts for $K_6$). Take the elliptic quadratic form $Q_4(dv) = \mathbf{1}[|dv| \in \{1, 2\}]$ on $\mathbb{F}_2^4$, its 4-cube fractional cut $F_4 = \{e_0, e_1, e_2, e_3\}$, and the symmetric Jordan–Wigner phase $\phi(v, i) = \operatorname{popcount}(v \bmod 2^i) \bmod 2$, which frustrates every square of $Q_4$:

$$\phi(v, i) \oplus \phi(v \oplus e_j, i) \oplus \phi(v, j) \oplus \phi(v \oplus e_i, j) = 1 \qquad (0 \le j < i < 4).$$

For a blue fractional parameter $r \in (0, 1/2]$ (equivalently low red probability $q = 1 - 2r$):

- if $dw \neq 0$, the edge is red when $Q_4(dv) \oplus \langle du, dw \rangle = 1$ and blue otherwise;
- if $dw = 0$ and $|dv| = 2$, the edge is red; if $dw = 0$ and $|dv| \in \{0, 3, 4\}$, the edge is blue;
- if $dw = 0$ and $dv = e_i$, the blue density is $2r$ when $a \oplus a' = \phi(v, i)$ and $0$ otherwise (red density $1 - \text{blue}$).

Counting orbits over $(u, v, w)$ produces 16 nonzero $(c, a, b, h, d)$ rows for $K_5$ and 25 rows for $K_6$ (41 rows in total), where $c \in \{0, 1\}$ marks colour, $(a, b, h)$ records fractional edge counts across distinct $w$-fibers, and $d$ is the cycle rank of the fractional subgraph. Evaluating the balanced split yields the exact monochromatic $K_n$ densities:

$$P_5(r) = \frac{7459 - 3220 r + 5010 r^2 - 770 r^3 + 185 r^4 + 40 r^6}{2^{22}},$$
$$P_6(r) = \frac{801256 - 175500 r + 320700 r^2 - 30420 r^3 + 12420 r^4 + 1002 r^5 + 2640 r^6 + 240 r^8 + 320 r^9}{2^{34}}.$$

With $q = 1 - 2r$, $P_5$ agrees identically with the 512-part polynomial of `[Kaw2026-89b]`, and $P_6$ agrees identically with the 2048-part polynomial of `[Par2026]`, `[Du2026-89c]`, and `[NW2026-89c]` (these keys are the catalogue's, defined under [Sources](#sources); the agreement is the claim of the original authors for the polynomials as stated there, and this study re-derives the polynomials from the construction above, not from their files).

## Certified rational bounds and algebraic minima

| Family | Parameter $r$ ($q = 1 - 2r$) | Exact fraction $P_n(r)$ | Decimal value | Gap vs. prior catalogue |
| :--- | :--- | :--- | :--- | :--- |
| $K_5$ prior (`[Kaw2026-89b]`) | $\frac{3417}{9883}$ ($\frac{3049}{9883}$) | `1610998912284106855769456749 / 977085763430832241672736210944` | `0.0016487794342918488682...` | baseline |
| $K_5$ compact | $\frac{15033}{43480}$ ($\frac{6707}{21740}$) | `1168152889275177906235096808569 / 708495548270167254878283366400000` | `0.0016487794342918463795...` | $-2.488708 \times 10^{-18}$ ($> 10^{-18}$) |
| $K_5$ tighter | $\frac{157879}{456634}$ ($\frac{70438}{228317}$) | `15673714979759994163603416177079938391 / 9506253325201064188052898478602128982016` | `0.001648779434291846379485...` | $-2.488718 \times 10^{-18}$ ($1.07 \times 10^{-23}$ tighter) |
| $K_6$ prior (`[NW2026-89c]`) | $\frac{1609}{5682}$ ($\frac{1232}{2841}$) | `74914549705283230600451866438529054135 / 1657108492662805434606443703473304860884992` | `0.74068776293521557521... * 2^-14` | baseline |
| $K_6$ compact | $\frac{19547}{69028}$ ($\frac{14967}{34514}$) | `215900042162730926088628274586379576970198961019 / 4775705051176300900732593966454836906269086029185024` | `0.74068776293521556787... * 2^-14` | $-4.480095 \times 10^{-22}$ ($> 10^{-22}$) |
| $K_6$ tighter | $\frac{88766}{313467}$ ($\frac{135935}{313467}$) | `177317484356058583191507813054634696381717660665298943 / 3922259566132139792965847407095371200939231757396361609216` | `0.7406877629352155678732... * 2^-14` | $-4.480449 \times 10^{-22}$ ($3.54 \times 10^{-26}$ tighter) |

The kernel-checked derivative sign changes (`stationary5` and `stationary6`) show that each polynomial has a stationary point in the following intervals. Uniqueness of the stationary point in $(0, 1/2]$ was checked numerically only (outside this repository) and is not kernel-checked; irrationality of its location is not shown either:

- $r_5^* \in \bigl(\frac{71423}{206577},\; \frac{157879}{456634}\bigr)$, with $P_5(r_5^*) = 0.0016487794342918463794850743\ldots$ (tighter witness within $10^{-27}$);
- $r_6^* \in \bigl(\frac{88766}{313467},\; \frac{19547}{69028}\bigr)$, with $P_6(r_6^*) = 0.74068776293521556787327272\ldots \cdot 2^{-14}$ (tighter witness within $3 \times 10^{-29}$).

## Why balanced refinements stop at the two-part sign split (unrefereed argument, not formalised)

**Status: conditional.** Steps 1–4 below are a written argument. They are not formalised and not machine-checked. What the repository checks are only the integer inequalities and identities computed from the orbit histogram: `2A >= R > U` and the diagonal-dominance gaps `2040` and `90500` (`check5`, `check6`, and the same quantities in the Python verifier), and the $K_6$ rank decomposition `2320 + 4515 + 1890` (recomputed by the Python verifier only; the Lean theorem `ranks` is a numeric sanity check on literal numerals and is not connected to the tables). The Schatten-4 reduction, the forest-row elimination and the "$s$ up to 1 is forced" step are not checked. The conclusion is argued only for refinements of the $F_4$ edges by balanced non-negative kernels, as stated below; it does not exclude other skeletons.

Suppose every fractional edge $e \in F_4$ is refined by an arbitrary non-negative balanced kernel $M_e(x, y) = 1 + \Delta_e(x, y) \ge 0$ of any refinement order $m \ge 2$ (or continuous), with unit row and column averages ($\mathbb{E}_y[\Delta_e] = \mathbb{E}_x[\Delta_e] = 0$) and $r M_e \le 1$.

1. **Forest rows vanish ($d = 0$):** integrating out leaves eliminates every $\Delta_e$, leaving forest contributions fixed at $(1-r)^e$ and $r^e$.
2. **Colour separation of cycles ($d \ge 1$):** in a red clique, diagonals at $|dv| = 0$ are blue ($Q_4(0) = 0$), so the only red cycle motif is a non-degenerate square $C_4$ of $Q_4$ (weight $R = 135$ for $K_5$, $R = 6615$ for $K_6$). In a blue clique, diagonals at $|dv| = 2$ are red ($Q_4 = 1$), so every blue cycle lives on repeated vertices of single fractional edges as complete bipartite subgraphs $K_{p,q}$ ($K_{2,2}$ weight $A = 75$ for $K_5$, $A = 4590$ for $K_6$).
3. **Four-cycle non-negativity and Schatten-4 bound:** on a red $C_4$, $\mathbb{E}[\prod_{i=1}^4 (1 - r M_{e_i})] = (1 - r)^4 + r^4(t(C_4; M) - 1)$. Non-negativity forces $t(C_4; M) \ge 0$, capping the red gain at $-r^4$ (dropping non-negativity lets balanced matrices with negative entries drive the four-cycle density negative: for $M = ((3,-1),(-1,3))$ one has $t(C_4; M) = 17$, but a cycle with three copies of $M$ and one copy of the flipped matrix $((-1,3),(3,-1))$ has density $-15$; the verifier computes both from the matrices). Schatten-4 Hölder gives $1 - t(C_4; M) \le \frac{1}{4}\sum_{i=1}^4 s_{e_i}$ with $s_e = \|\Delta_e\|_{S_4}^4 = t(K_{2,2}, M_e) - 1$, so attaining $t(C_4; M) = 0$ forces average $s_e \ge 1$.
4. **Sharp kink at $s = 1$:** on $s \in [0, 1]$ and $r \in (0, 1/2]$, blue cycle costs grow with slope at most $U r^4$, while red $C_4$ gain has slope $-R r^4$. The certified inequalities $2A \ge R > U$ (`150 >= 135 > 85` for $K_5$; `9180 >= 6615 > 5697.5` for $K_6$) force $s$ up to $1$, where red gain saturates and higher $s$ (such as $m \ge 3$ permutation splits) strictly increases blue $K_{p,q}$ counts. The companion diagonal-dominance gaps `T - W - 4*(K - R) = 2040` ($K_5$) and `90500` ($K_6$) and the $K_6$ affine fiber-rank decomposition `2320 + 4515 + 1890 = 8725` (`2 * 1890 > 2320`) are kernel-checked alongside the bounds.

The original submission also reported orbit-by-orbit directional derivatives at $r_n^*$ (boundary-lock margins of about $+7.12 \times 10^{-6}$ for $K_5$ and $+3.89 \times 10^{-8}$ for $K_6$) and a block-Walsh diagonalisation of the $K_5$ pair-density matrix (minimum eigenvalue about $+9.31 \times 10^{-4}$ over 511 directions). **No script or log for these computations is in this repository, they are not reproduced here, and nothing in this study depends on them.** The sentence "moving below $P_5(r_5^*)$ or $P_6(r_6^*)$ requires a different base incidence skeleton" is therefore only the conclusion of the unrefereed argument above for balanced kernel refinements of the $F_4$ edges, and is not established here.

## Check

Run from this directory with Lean 4.36.0 and Python 3. [CI](../../.github/workflows/ramsey-multiplicity-k5-k6-ci.yml) runs all of it (Python 3.11, 3.12, 3.13).

```sh
lake build
lake env leanchecker --fresh RamseyMultiplicityK5K6Records
lake env lean VerifyAxioms.lean | diff - axiom_audit.log
python3 -I -B verify_ramsey_k5_k6.py
python3 -I -O -B verify_ramsey_k5_k6.py
python3 -I -B -W error verify_ramsey_k5_k6.py
python3 -I -B crosscheck_graphon_sampling.py   # about 70 s
```

- `RamseyMultiplicityK5K6Records.lean`: Pure `Init` (Lean 4.36.0, zero Mathlib), 13 theorems (`check5`, `check6`, `bound5`, `bound5_exact`, `bound5_tight`, `bound5_tight_exact`, `bound6`, `bound6_exact`, `bound6_tight`, `bound6_tight_exact`, `stationary5`, `stationary6`, `ranks`); `lakefile.toml` sets `-DwarningAsError=true`. [VerifyAxioms.lean](VerifyAxioms.lean) prints `#print axioms` for every theorem; the committed [axiom_audit.log](axiom_audit.log) shows no axioms for any of them and CI diffs against it. No `sorry`, `admit`, `axiom`, `native_decide` or `unsafe`.
- `verify_ramsey_k5_k6.py`: Python standard library (`fractions.Fraction`) only, no `assert` nodes in the AST. It regenerates all 41 orbit rows from scratch, verifies the Jordan–Wigner phase identity and the balanced-matrix controls, reproduces both prior catalogue fractions and all four tightened fractions, verifies both derivative brackets, and rejects 20 negative controls. Note that `count()` classifies edges by Hamming weights of vertex differences only; the Jordan–Wigner phase is verified in isolation (`signs(phase)`) and does not enter the orbit histogram.
- `crosscheck_graphon_sampling.py`: an independent, seeded, integer-only sampling check that evaluates the explicit 512-part and 2048-part graphons from their edge rules (phase included) at $r = 0$ and $r = 1/2$, where every density is $0$ or $1$, and tests the number of monochromatic $n$-tuples against $P_n(r)$ with a 5-sigma binomial test in exact rational arithmetic. At these sample sizes it has a precision of a few percent ($K_5$) to about ten percent ($K_6$) of $P_n$ and only catches gross errors in the polynomials; it does not replace an exact count, and at $r = 0$ the phase plays no role. It does not evaluate the graphon at the witness values of $r$.

## Sources

The catalogue is [teorth/optimizationproblems](https://github.com/teorth/optimizationproblems); the rows below are on its pages [`constants/89b.md`](https://github.com/teorth/optimizationproblems/blob/main/constants/89b.md) ($K_5$, $C_{89b}$) and [`constants/89c.md`](https://github.com/teorth/optimizationproblems/blob/main/constants/89c.md) ($K_6$, $C_{89c}$). The commit `4d32733b` named in the original submission is a short hash that could not be resolved from the environment in which this was edited; the catalogue has moved since, so the comparison is against the quoted rows, whose exact fractions the verifier reproduces (`P(old r)` equals the stated prior fraction), not against a particular snapshot.

- `[Kaw2026-89b]` R. R. Kawane, *Exact Rational Upper Bound $C_{89b} < 0.001648779434292$ for the $K_5$ Ramsey Multiplicity Constant via Closed-Form Optimization of $W_{512}(q)$*, Zenodo, 14 December 2026, [doi:10.5281/zenodo.25226277](https://doi.org/10.5281/zenodo.25226277). Catalogue row for $C_{89b}$ with value $1610998912284106855769456749/977085763430832241672736210944$ (the $K_5$ prior above).
- `[Par2026]` A. V. Parmar, *Certified 2048-block non-Cayley balanced sign-split $\mathrm{VO}^-(10,2)$ step graphon and Lean 4 formalization for the Ramsey multiplicity of $K_6$*, [github.com/avp1598/c89c-ramsey-k6](https://github.com/avp1598/c89c-ramsey-k6/tree/cd0b303dc2371606359651f13a026dac4ee12cb5), 1 December 2026, commit `cd0b303dc2371606359651f13a026dac4ee12cb5`.
- `[Du2026-89c]` G. Du, *Rational edge-weight refinement ($183/422$) and Lean 4.36.0 formalization for the Ramsey multiplicity of $K_6$*, December 2026, [formalization @ `834b98b2b97e`](https://github.com/math-optimization-problems/c89c-ramsey-multiplicity-k6/tree/834b98b2b97ec83816a40ba15d0d753ff7e23a72/upper-bound-lean).
- `[NW2026-89c]` Devin Wright (NIGHTFALL), *A rational cut weight for the Ramsey multiplicity of six-cliques*, 16 December 2026, [construction and replay](https://github.com/d3lefts/d3lefts/tree/211239ad097ed1bfa2ee3556dffde23b696d262f/research/optimization-constants/2026-12-16/89c). Catalogue row for $C_{89c}$ with value $74914549705283230600451866438529054135/1657108492662805434606443703473304860884992$ (the $K_6$ prior above), marked there as having no external verification claimed.
