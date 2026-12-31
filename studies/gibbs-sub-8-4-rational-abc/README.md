# Sub-7.65 Rational `abc` via Three-Puncture Gibbs Counting and Effective Diophantine Bounds

Seven Lean `4.36.0` modules built directly on stock upstream [`lsernau/abc-lean`](https://github.com/lsernau/abc-lean) at commit `6b1a33c1a32933e35fb9584b09ac00f74f4eea16` (zero modified upstream files), together with an exact-$\mathbb{Q}$ Python verification script and a structural obstruction note.

## Main results

### 1. Three-puncture Gibbs counting and sub-7.65 rational `abc` (`lean/GibbsBreakthroughAbc.lean`)

Inside the Witt-vector auxiliary polynomial engine of `New.Vojta.Abc.WittVanishingOnLine` and `New.Vojta.AuxiliaryPolynomial.Main`, the double-exponential inner slope of the explicit rational `abc` inequality drops from upstream $12$ (and earlier $1437/128$ and $26879/3200$ refinements) to

$$\frac{12233}{1600} = 7.645625 < \frac{153}{20} = 7.65 < 8 < \frac{42}{5} < \frac{1437}{128} < 12.$$

For every $n \in \mathbb{N}$ and coprime positive integers $a + b = c$, `GibbsBreakthroughAbc.abc_explicit_sub_7_65` proves

$$c \le \exp\!\left(2^{2^{E(n)}}\right)\operatorname{rad}(abc)^{1 + \frac{1}{n+1}},$$

with `depth n = (24466 * (n + 2) - 16000 + 6399) / 6400` and `exponent n = 2 * depth n + ((depth n + 23) * (depth n + 3)).log2 + 69`. Clean linear corollaries give `153 * n / 20 + 120` (`abc_explicit_linear_153_20`) and `8 * n + 100` (`abc_explicit_linear_8`) for all $n \in \mathbb{N}$; `exponent n` strictly beats upstream $12n + 89$ and the earlier $91/8$ and $181/16$ bounds for every $n \ge 2$, and lies strictly below $(1437/128)n$ (with zero additive offset) for every $n \ge 27$.

Four internal mechanisms account for the entire drop without modifying any upstream file:

1. **Exact two-sided harmonic sandwich (`meanHigherWeight_sandwich`, `harmonicReal_sub_log_ge`, `meanDeficit_add_meanHigherWeight`, `gibbsMean_sub_le`):** from $1/t - 1/2 \le 1/(e^t - 1) \le 1/t$, the mean higher Witt weight satisfies $H_m / \beta - p^m \le \mathbb{E}_\beta[U] \le H_m / \beta$, capturing the Euler–Mascheroni constant $\gamma / \log 2 \approx 0.8327$ directly inside the Siegel count via $E(c) + \mathbb{E}_\beta[U] = c + \mathbb{E}_\beta[(U - c)_+]$.
2. **Free unit-order scaling (`hasPoleOrderLE_one`):** at $e = +1$, `poleOrder D D M (fun _ => 1) = 0`, so every jet polynomial satisfies `HasPoleOrderLE` at $e = +1$ with zero linear conditions; the $-q$ removed from the positive pole series cancels the upper-tail excess $q$ from $\mathbb{E}_\beta[(U - L)_+]$ identically.
3. **Infinity deduplication (`hasPoleOrderLE_translate_of_neg`):** for any negative exponent $e < 0$ and any constant $c \in W_p(K)$, $c + u^e w = u^e (c u^{-e} + w)$ with $-e > 0$, so `(u, w) ↦ (u, c u^{-e} + w)` is a polynomial Witt substitution. Every negative-exponent pole bound at $0$ therefore transfers to `translate c P` at zero cost. This collapses the four pole series at $0, 1, \infty_0, \infty_1$ to the three punctures $\{0, 1, \infty\}$ of $\mathbb{P}^1 \setminus \{0, 1, \infty\}$, halving the negative-exponent pole cost and restoring equal optimal margins $i_1 = i_2 = 1500$ at $b = 6400$, $D = 6400 l + 16000$, $u = 22964$, $j = 24465$, and chart radius $r = 96 D$.
4. **Sharpness negative control (`gibbs_three_puncture_sharpness_wall`):** any three-puncture Gibbs certificate $2(E(L) + P_+) + P_- < E(U)$ must satisfy $2L + 2P_+ + P_- < U + H_m/\beta + m e^{-\beta U}/\beta$. See [`OBSTRUCTION_ANALYSIS.md`](OBSTRUCTION_ANALYSIS.md) for the exact linear-tail infimum ($7.64422$) and exact Gumbel infimum ($7.50656$).

### 2. Universal parametric arbitrary-step rational `abc` (`lean/ParametricRationalAbc.lean`)

`parametric_step_abc_explicit` unifies every finite-step linear envelope $k \ge 1$ on the three-puncture engine (`63/8` at $k = 16$, `31/4` at $k = 32$, `123/16` at $k = 64$, `491/64` at $k = 128$), proves `tendsto_stepSlope` $\to 12233/1600$, derives the $\varepsilon$-sharp ceiling `abc_slope_12233_1600_add_eps` for every $\varepsilon > 0$, and certifies via `finite_step_strictly_above_infimum` that no finite-step linear envelope attains the infimum. The same module algebraically unifies the earlier $1437/128$ step sequence ($91/8$, $181/16$, $361/32$, $45/4$) and proves `sub_7_65_beats_every_classical_step` for all $k \ge 1$ and $n \ge 27$.

### 3. Universal varying-exponent multi-term Fermat–Catalan finiteness (`lean/MultiTermFermatCatalan.lean`)

Built on the three self-contained helper modules `GenericHyperplaneJacobian.lean`, `GenericManyTermAbc.lean`, and `GenericFermatCatalan.lean` (all on stock upstream `abc-lean`), `egyptian_gap_aux` and `egyptian_gap_real` establish an elementary recursive lower bound $1 - \sum_{i=0}^m 1/p_i \ge 1 / D_{m+1}$ depending solely on the arity $m$. That fixes a single precision $B_m = \max(m+1, 2 D_{m+1})$ and a single exceptional locus `HasRelationOfSize (universalE m)` valid simultaneously across all varying exponent tuples with $\sum_{i=0}^m 1/p_i < 1$, proving explicit height bounds (`universal_fermat_catalan_bound`) and finiteness (`universal_fermat_catalan_finite`) for every arity $m \ge 2$. Specialisations settle $x^5 + y^6 + z^7 + w^8 = u^9$ (`generic_56789_finite`, margin $137/2520$) and five-term generalised Beal equations with $p_i \ge 6$ (`generic_five_term_beal_finite`, margin $1/42$). Two kernel-verified infinite families (`nonprimitive_56789_infinite`, `relation_locus_4term_fermat_infinite`) certify necessity of primitivity and relation-locus exclusion.

### 4. Baker-free Schinzel–Tijdeman superelliptic finiteness and explicit Pillai–Tijdeman bounds (`lean/EffectiveSuperellipticPillai.lean`)

Evaluating the cross-ratio $z$ of three distinct roots of a squarefree polynomial $P \in K[X]$ of degree $\ge 3$ compresses the logarithmic radical at every good prime by $3/m$, giving `superelliptic_logRadical_le`: $\operatorname{logRadical}(z) \le \operatorname{truncatedCount}(S) + (3/m)h(z) + (\log 2)/m$. Combined with `abc_inequality_slope_one 7` (slope $9/8$, margin $5/32$), this proves a Baker-free height bound uniform across all $m \ge 4$ (`schinzel_tijdeman_height_bound`) and full rational-point finiteness of $\{(x, y, m) \in K \times K \times \mathbb{N} \mid m \ge 4 \land 0 < h(y) \land A y^m = P(x)\}$ over every number field $K$ via `P.SplittingField` (`schinzel_tijdeman_finite`). Two counterexamples (`schinzel_tijdeman_unit_sharp`, `schinzel_tijdeman_nonsquarefree_sharp`) certify sharpness of both hypotheses.

Evaluating `GibbsBreakthroughAbc.abc_explicit_sub_7_65` at $n = 42$ gives `exponent 42 = 415` (compared to upstream $593$, saving $178$ powers of two in the double exponential), yielding completely explicit closed-form bounds:

- **Generalised Fermat–Catalan (`effective_generalized_fermat_catalan`):** $A x^p + B y^q = C z^r$ with $\gcd(x,y,z)=1$ and $1/p + 1/q + 1/r < 1$ implies $C z^r \le \exp(903 \cdot 2^{2^{415}})(ABC)^{1827}$.
- **Pillai–Tijdeman (`effective_pillai_bound`):** $A x^p = B y^q + C$ with $x,y,p,q > 1$ and $(p,q) \ne (2,2)$ implies $A x^p \le \exp(903 \cdot 2^{2^{415}})(BCA)^{1827}$ and $\max(p, q) \le (903 \cdot 2^{2^{415}} + 1827 \log(BCA)) / \log 2$.
- **Catalan–Tijdeman (`effective_catalan_tijdeman_bound`):** $x^p - y^q = 1$ with $x,y,p,q > 1$ implies $\max(p, q) \le 903 \cdot 2^{2^{415}} / \log 2$.

## Reproduce

```sh
cd studies/gibbs-sub-8-4-rational-abc
lake exe cache get Mathlib  # optional Mathlib cache
lake build GibbsSub84RationalAbc
for mod in GibbsBreakthroughAbc ParametricRationalAbc GenericHyperplaneJacobian \
           GenericManyTermAbc GenericFermatCatalan MultiTermFermatCatalan \
           EffectiveSuperellipticPillai; do
  lake env leanchecker -v "$mod" || exit 1
done

python3 -I -B scripts/oracle_parametric_abc.py
python3 -I -O -B scripts/oracle_parametric_abc.py
python3 -I -B -W error scripts/oracle_parametric_abc.py
```

## Verification and honest scope

- All seven modules compile under Lean `4.36.0` with `-DwarningAsError=true`, pass module-level `leanchecker -v` replay (exit `0`), contain zero `sorry`, `admit`, custom `axiom`, `native_decide`, or `unsafe`, and depend solely on standard axioms `[propext, Classical.choice, Quot.sound]`.
- The modules inherit the validity of upstream `lsernau/abc-lean` at the pinned revision and do not provide an independent proof of `abc` or Vojta's inequality. Module-level `leanchecker -v` covers all seven local modules against the compiled upstream environment; a full `--fresh` transitive replay of Mathlib + `abc-lean` was not rerun here.
- The constants ($2^{2^{415}}$, etc.) remain doubly exponential and are effectivity ceilings rather than practical search bounds.
