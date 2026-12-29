# Sub-62.02 Unrestricted and Sub-56.84 Binary Variance–Influence Records and Non-Hilbert Krein Duality

For every finite heterogeneous rational product space $\prod_{i=1}^d (\{0,\dots,m_i-1\}, p_i)$ (arbitrary nonempty alphabets $m_i \ge 1$ and arbitrary rational marginals $p_i$, including zero-mass atoms) and every Efron–Stein degree-$\le 2$ function $f$ satisfying $|f| \le B$ and $\max_i \operatorname{Inf}_i(f) \le M$,

$$\operatorname{Var}(f)^2 \le \frac{24226084}{390625}\, B^2 M = 62.01877504\, B^2 M < 62.02\, B^2 M.$$

When every coordinate is binary ($m_i \le 2$, arbitrary heterogeneous Bernoulli marginals including $0$ and $1$), the constant drops further to

$$\operatorname{Var}(f)^2 \le \frac{56837}{1000}\, B^2 M = 56.837\, B^2 M < 57\, B^2 M.$$

The unrestricted bound improves on the previous heterogeneous record ($86.92$) by more than $24.90$, clears the $69.9411 = (2\sqrt{3}(1+\sqrt{2}))^2$ simplex-switching barrier by more than $7.92$, and even betters the previous binary record ($62.2238$) across unrestricted finite alphabets. The binary bound improves on $62.2238$ by more than $5.38$. Alongside these bounds, the study proves exact non-Hilbert Krein duality and obstruction theorems establishing why rational super-heat curvature smoothing works in every Hilbert signature ($\sigma \ge 0$) yet breaks down for every indefinite Krein signature ($\sigma_i > 0, \sigma_j < 0$) and every exponent $p \ge 1$, together with a seven-witness metric-hierarchy separation (including a minimal five-point integer witness in $\ell_2^2 \setminus \mathrm{CUT}_5$) and universal Schatten-2 / Schatten-4 matrix duality.

## Mechanism

Coordinatewise owner-cover proofs of $\operatorname{Var}(f)^2 \le C B^2 M$ factorise the constant as $C = (U \alpha + K_{\mathrm{own}} \beta)^2$, where $U$ governs the integrated section-variation budget $\sum_i \mathbb{E}[\sqrt{\operatorname{Var}_i(f)}] \le U B$, $K_{\mathrm{own}}$ governs the edge-owner increment cover $\sum_i c_i \le K_{\mathrm{own}} B$, and $(\alpha, \beta)$ are the slope and intercept of the site-level shifted-Hilbert inequality $t_i \le \alpha u_i + \beta c_i$. All three bottlenecks fall together here (see [BOTTLENECK_ANALYSIS.md](BOTTLENECK_ANALYSIS.md) for the full factorisation and obstruction ledger):

1. **Integrated square-domain switching ($U = 4$ for all finite alphabets).** Pairing each coordinate with an independent copy over the product square $[0,1]^2$ replaces pointwise one-sided simplex switching ($U = 2(1+\sqrt{2})$) by an exact Popoviciu–Span inequality on every finite marginal, reducing the unrestricted section budget to $U = 4$ and removing the $69.9411$ wall directly.
2. **Directed binary forest orientation ($K_{\mathrm{own}} = \frac{3\sqrt{3}}{2}$ for $m_i \le 2$).** Ordering binary coordinates by minority atom weight $q_i = \min(p_{i,0}, p_{i,1}) \le 1/2$ directs every unordered pair toward its larger-$q$ endpoint, where $(1-q_j)^2 q_i(1-q_i) \le 27/256$. Selecting the heaviest outgoing edge at each vertex produces a rooted forest that splits by depth parity into two star-forests, each bounded by $4B$ via sign-averaged four-point differences, giving $\sum_i c_i \le \frac{3\sqrt{3}}{2} B$ (with exact rational upper bound $\frac{3}{2}\cdot\frac{1732051}{1000000} B$). A depth-$(n+1)$ $D$-ary branching tree attains $\frac{8n}{n+1}(1-1/D) \to 8$ (already $72/11 > 6$ at $D = n = 10$), proving the $8B$ forest sum is asymptotically sharp.
3. **Breaking the $(L^1, L^2, L^4)$ Hölder ceiling $\alpha = \sqrt{3}$ with a pure-algebra square-root Bellman potential ($\alpha = 1729/1000$, $\beta = 1199/5000$).** Direct fourth-moment Hölder bounds stall at $\alpha = \sqrt{3} \approx 1.73205$ as $c/t \to 0$. On the small-increment regime $c/t \le 3/250$, backward induction on the rational square-root potential $R_k = \sqrt{\|S_k\|^2 + h_k^2}$ with parameters $(b, k, d) = (25/16, 144/157, 127/250)$ clears $(\alpha, \beta) = (1729/1000, 1199/5000)$ using only rational square-root brackets and a cubic sum-of-squares identity—no real analysis, exponentials, or calculus. On the complementary regime $c/t \ge 3/250$, two-square elimination of the deterministic fraction $\theta$ reduces $(1-\beta x)^2 Q(\theta, x) \le \alpha^2$ to five degree-6 polynomials whose Bernstein coefficients are strictly positive on exact rational subintervals covering $[3/250, 1/\beta]$.

Substituting $U = 4$, $\alpha = 1729/1000$, $\beta = 1199/5000$, and $K_{\mathrm{own}} = 4$ yields $(4\cdot\frac{1729}{1000} + 4\cdot\frac{1199}{5000})^2 = \frac{24226084}{390625} = 62.01877504$. Replacing $K_{\mathrm{own}} = 4$ by $\frac{3}{2}\cdot\frac{1732051}{1000000}$ yields an exact rational square strictly below $56837/1000 = 56.837$.

## Non-Hilbert Krein Duality and Obstruction Hierarchy

The companion formalisation in `lean/NonHilbertKreinDuality.lean` isolates the geometric boundary separating Hilbert smoothing from non-Hilbert and indefinite metrics:

- **Exact super-heat curvature duality:** For the rational super-heat kernel $F_p(z, v) = v^{p-\gamma_p}(v + a_p Q_\sigma(z))^{-p}$ on a general diagonal signature $\sigma : \operatorname{Fin} d \to \mathbb{Q}$, the exact spatial–variance operator factors as a sum of squares weighted by $\sigma_i \sigma_j$. It is everywhere non-negative whenever $\sigma \ge 0$, yet becomes strictly negative for every indefinite signature ($\sigma_i > 0, \sigma_j < 0$) and every $p \ge 1$, even though the midpoint parallelogram defect vanishes identically on every diagonal Krein form.
- **Universal integer hypermetric theorem and seven-witness metric hierarchy:** Every finite cut-cone metric satisfies $\sum_{i,j} b_i b_j d(i, j) \le 0$ for all integer vectors with $\sum_i b_i = 1$. Alongside six classical witnesses (`tripod`, `rect345`, `c4`, `oct`, `k23`, `k33`), a minimal five-point integer Euclidean-squared metric `l2sq5Dist` on $\{(0,1,2),(0,-1,2),(0,0,0),(-1,0,2),(-1,0,0)\}$ exhibits an explicit $+4$ five-gonal hypermetric violation at $b = (1, 1, -1, -1, 1)$, separating $\ell_2^2 \setminus \mathrm{CUT}_5$ strictly from the cut cone.
- **Universal Schatten-2 / Schatten-4 matrix duality:** Every $n \times n$ rational matrix $A$ satisfies $\frac{1}{n}\|A\|_{S_2}^4 \le \|A\|_{S_4}^4 \le \|A\|_{S_2}^4$, with sharp equality attained by rank-1 matrices on the right and $I_n$ on the left, while $I_2$ under the indefinite signature $\operatorname{diag}(1, -1)$ sits in the Krein null-cone with vanishing quadratic trace form and strictly positive Schatten-4 norm.

## Formal Verification and Scope

All 251 public theorems are formalised in standalone Lean 4.36.0 depending solely on `Init` (zero Mathlib, zero `sorry`, zero custom axioms, zero `native_decide`, zero `unsafe`):

| Module | Public theorems | Contents |
|---|---:|---|
| `lean/NonHilbertKreinDuality.lean` | 89 | Indefinite Krein curvature, exact super-heat perfect-square duality, integer hypermetric theorem, 7-witness metric hierarchy (`l2sq5Dist`), Schatten-2/4 duality |
| `lean/Q2BellmanCertificates.lean` | 53 | Pure-`Rat` bisection $\sqrt{\cdot}$, weighted Cauchy–Schwarz and $(L^1, L^2, L^4)$ Hölder, integrated Popoviciu–Span lemma, binary $27/256$ SOS, Bellman algebraic step & cubic SOS, two-square $\theta$-elimination, 5-interval degree-6 positive Bernstein certificates, exact constant bounds, branching-tree sharpness ($72/11 > 6$) |
| `lean/Q2Sub63Sub57Record.lean` | 109 | Finite-product Fubini calculus, Efron–Stein degree-$\le 2$ orthogonal decomposition, integrated $4B$ section-variation budget, unrestricted $4B$ greedy-matching owner cover, binary $\frac{3\sqrt{3}}{2} B$ directed-forest owner cover, shifted-Hilbert moments and backward Bellman induction, master assembly (`unrestricted_heterogeneous_q2_sub6202`, `unrestricted_heterogeneous_q2_shatters_hilbert_wall`, `binary_heterogeneous_q2_sub5684`, `binary_heterogeneous_q2_sub57`), exact degree-1 (`1`) and 2-bit OR (`9/8`) sharpness witnesses |

Every theorem is audited via `lean/CheckAxioms.lean` (all axioms within `[propext, Classical.choice, Quot.sound]`) and replayed through both `leanchecker -v` and `leanchecker --fresh`. The independent exact-rational Python oracle `verify_q2_nonhilbert.py` (stdlib `fractions.Fraction` and `int` only, zero floats, zero AST `Assert` nodes, five explicit negative controls rejected) reproduces every constant, Bernstein positivity certificate, branching-tree sequence, finite-product test instance, super-heat breakdown, hypermetric witness, and Schatten duality check byte-identically under `-I -B`, `-I -O -B`, and `-I -B -W error`.

### Scope Boundaries and Open Problems

- **Finite rational product spaces:** The Lean theorems hold unconditionally for every finite heterogeneous product space with rational marginals and rational-valued degree-$\le 2$ functions. Extension to continuous product measures follows by standard dyadic discretisation but is not formalised here.
- **Sharpness gap:** The best explicit degree-2 lower bound formalised in `Q2Sub63Sub57Record.lean` is $C \ge 9/8$ (2-bit OR). Determining the sharp unrestricted or binary degree-2 constant—and in particular whether a sharper small-$x$ Bellman potential (approaching $\alpha \to \sqrt{\pi/2}$) or a non-Hilbert global functional closes the gap between $9/8$ and $56.837$ / $62.0188$—remains open.

## Reproducibility

```bash
# 1. Compile all three Pure-Init Lean 4.36.0 modules with warnings as errors
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH"
OUT="$(mktemp -d)"

LEAN_PATH="$OUT" lean -DwarningAsError=true -o "$OUT/NonHilbertKreinDuality.olean" lean/NonHilbertKreinDuality.lean
LEAN_PATH="$OUT" leanchecker -v NonHilbertKreinDuality
LEAN_PATH="$OUT" leanchecker --fresh NonHilbertKreinDuality

LEAN_PATH="$OUT" lean -DwarningAsError=true -o "$OUT/Q2BellmanCertificates.olean" lean/Q2BellmanCertificates.lean
LEAN_PATH="$OUT" leanchecker -v Q2BellmanCertificates
LEAN_PATH="$OUT" leanchecker --fresh Q2BellmanCertificates

LEAN_PATH="$OUT" lean -DwarningAsError=true -o "$OUT/Q2Sub63Sub57Record.olean" lean/Q2Sub63Sub57Record.lean
LEAN_PATH="$OUT" leanchecker -v Q2Sub63Sub57Record
LEAN_PATH="$OUT" leanchecker --fresh Q2Sub63Sub57Record

LEAN_PATH="$OUT" lean lean/CheckAxioms.lean
rm -rf "$OUT"

# 2. Run the float-free exact-rational Python oracle across all three strict modes
python3 -I -B verify_q2_nonhilbert.py
python3 -I -O -B verify_q2_nonhilbert.py
python3 -I -B -W error verify_q2_nonhilbert.py
```
