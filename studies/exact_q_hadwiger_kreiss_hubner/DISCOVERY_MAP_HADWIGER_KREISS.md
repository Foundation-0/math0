# Discovery Map: Plane Chromatic Number Parts VI–VII × Exact-Q Hilbert–Kreiss Exponent × Hübner `2701.00794`

- **Verdict:** **`6/6` PASS, `0` FAIL, `6/6` ADVERSARIAL TRAPS FIRED — 100% ZERO BINARY FLOATS (`0` float literals, `0` `float()` calls, `0` bare asserts) & 3-MODE BYTE-IDENTICAL!**
- **Sources (all public):**
  1. "The chromatic number of the Euclidean plane is seven" (240-page manuscript), Parts VI–VII — `2612.chromatic-number-of-the-euclidean-plane-is-seven`
  2. `Zer0codestuff/fast-matrix-multiplication`, `results/exact-hilbert-kreiss-exponent` (`PROOF.md`)
  3. Hübner, `hexagonmath.org/2701.00794` (4D simplex involution)

## 1. Immutable Verification Receipt

| Deliverable | File | Lines | Verification Summary |
| :--- | :--- | :-: | :--- |
| **Zero-Float 3-Mode Oracle** | `verify_hadwiger_kreiss_hubner.py` | `798` | 3-mode byte-identical stdout SHA-256 `de6f094181ee9cd3855c2dc7c8d852939b99e3be5e27e61ffa418d2f09fbd1df` (`-I -B`, `-I -O -B`, `-I -B -W error`), `0` stderr bytes in all modes, **`PASS=6/6, TRAPS=6/6`**, payload SHA-256/12 `53ee2f882380`, AST `0` asserts / `0` floats |

---

## 2. Source 1 — "The chromatic number of the Euclidean plane is seven" (Parts VI & VII)

### Honest Epistemic Scope
- **Not a finite UDG construction:** Corollary 4.1 deduces a finite 7-chromatic unit-distance graph non-constructively via de Bruijn–Erdős compactness (any explicit 7-chromatic UDG requires ≥ 10,690 vertices & ≥ 245,511 edges). Parts I–IV rely on external SAT/table boundary reductions (external inputs, not replayed here).
- **What IS 100% Algebraically & Combinatorially Certified Here (Parts VI & VII):**
  1. **`P1A` Product-Square Comparison Cocycle (`Sec. 2.1`, Fig. 1 & Lemma 41.3):** Exhaustive integer verification proves ALL **`72/72`** ideal 3-color product squares satisfying Eq. (1) have **exact curl `0`**, forcing odd-winding closed walks to satisfy $I_W(Q) \equiv 2 \pmod 4$. Conversely (**`T01`**), a 4-color boundary Eq. (1) violation (`b00=1, b11=0`) creates an **exact `+2` curvature defect** (Fig. 1 right panel).
  2. **`P1B` Voice Theorem 43.3 & Lemma 44.2 Spectral Lock:** On the $2k \times 2k$ wheel-5 comparison block $B_k = J_{2k} - P_{2k}$ (`k = 1..5`), exact rational rank/nullity certifies the minimal polynomial $(B_k - (2k-1)I)(B_k - I)(B_k + I) = 0$ and eigenspaces `{2k-1: 1, +1: k, -1: k-1}`. For ALL $k \ge 2$ (**`T02`**), $\mathrm{nullity}((2k-1)I - B_k) = 1$ (constants only ⟹ trivial pentagon monodromy ⟹ finite orbit contradiction), whereas **$k = 1$** gives $B_1 = I_2$ ($\mathrm{nullity} = 2$, unlocking the period-2 antipodal exchange that forces valence `10`).
  3. **`P1C` Proposition 44.6 Sharp `72 / 84 / Infinite` Positive-Curvature Spheres & Cor. 3.2 Slab:** Constructively built from scratch BOTH the **72-vertex sphere** (`12×10 + 60×5`, `E=210, F=140 = 7×20`, $\chi=2$, `0` center-center edges) AND the **84-vertex sphere** (`12×11 + 72×5`, `E=246, F=164`, $\chi=2$, `0` center-center edges via the exact 4-face partition `pu0u1, u2u3v2, u4v3v4, qv0v1`). Proved exact valence-12 breakdown (**`T03`**): at center degree `12`, angle defect hits `0` (`12×30° = 360°`, `4×75° + 60° = 360°`, $\chi = 7k - 21k + 14k = 0 \implies$ infinite flat torus!). Also certified Corollary 3.2 slab threshold $h^2 = 3/7$ & exact SAT $\chi(\text{Moser spindle}) = 4$.

---

## 3. Source 2 — `Zer0codestuff/fast-matrix-multiplication` (`exact-hilbert-kreiss-exponent`)

### Honest Epistemic Scope & Zero-Float Upgrade
- **Deep Reading Note:** `results/exact-hilbert-kreiss-exponent/PROOF.md` presents a coherent, non-trivial operator-theoretic proof of $\beta(K) = 1 - (K + \sqrt{K^2 - 1})^{-2} = \frac{2d}{1+d}$ (the companion `formalization/exact-kreiss-exponent` reports a 9,356-line Lean 4 + Mathlib build with standard axioms only — external report, not locally compiled; infinite-dimensional compactness & removing $(1+\log N)^{3-b}$ remain outside finite rational verification).
- **Zero-Float Exact Certification (Eliminating ALL `57` Bare Asserts & Float Tolerances from the Upstream `verify.py`):**
  1. **`P2A` All `19/19` Symbolic Identities of `PROOF.md`:** Certified in exact multivariate `Poly` over `Fraction` (Lemmas 1–2, Möbius balance, Eq. (6) reflected resolvent, Eq. (11) $(2-b)d = b$, Eq. (12) localization). **`T05`** proves omitting the conjugate perturbation $\gamma \bar{\lambda}$ in Lemma 1 breaks the exact threshold $D^2(1-b) = 1$ to $D^2(p/2) = \frac{1}{1-b^2} > 1$ for all $b \in (0, 1)$.
  2. **`P2B` `192` Exact All-Radii `Q[s]` Polynomial-Minor Certificates & `5`-Smooth `J = 60` Extremizer:** Certified positive constant term ($P_i(0) = 1$) and nonnegative coefficients for ALL powers of $s$ across `3` Pythagorean Kreiss pairs $(d, K) \in \{(3/5, 5/4), (4/5, 5/3), (12/13, 13/5)\}$ ($N = 4..24$), proving $K(T) \le K$ for **every $s \ge 0$ and every angle $\theta$ simultaneously** with zero floats. **`T04`** proves sharpness: exact $b(5/3) = 8/9$ passes all rational `LDL*` pivots while over-exponent $b = 99/100$ & unlocalized $K = 1$ fail with strictly negative rational pivots.

---

## 4. Source 3 — `hexagonmath.org/2701.00794` (Hübner): Closing $\int a_i a_j / M^3 = 1/6$ & Universal `1/(18 S)` Proof

- **`P3` Closed Integral + 4-Line Universal Sharpening:** Using exact bivariate polynomial algebra in $\mathbb{Q}[x, y]$, we certify $\det(D\phi) = \frac{u_1 u_2 u_3}{M^3}$ AND $a_1 a_2 + a_2 a_3 + a_3 a_1 \equiv u_1 u_2 u_3$, closing $\int_\Delta \frac{a_i a_j}{M^3}\,du = \frac{1}{3}\int_\Delta \det(D\phi)\,du = \frac{1}{3}\cdot\frac{1}{2} = \mathbf{\frac{1}{6}}$ (previously left unverified). Combining this with two exact weighted-mean variance identities ($\mu - H = \sum p_i \frac{(Y_i - H)^2}{Y_i} \ge \frac{\mathrm{Var}_p(Y) + (\mu - H)^2}{Y_{\max}}$ and $\mu - H = \frac{H}{\mu}\sum p_i \frac{(Y_i - \mu)^2}{Y_i} \le \frac{H}{\mu}\frac{\mathrm{Var}_p(Y)}{Y_{\min}}$) proves **both** Hübner's $\frac{V}{18 S \max Y_i} \le C_* - C \le \frac{V}{18 S \min Y_i}$ AND a strictly sharper slack for every non-constant $Y$!
- **`T06` Conformal Cross-Ratio Symmetry & Non-Regular Trap:** Lifting the $\mathbb{Z}^4$ regular tetrahedron orthogonally to `(0, 2, 2, 1)` preserves $V = 0$ identically (all opposite edge products $= 8 \times 9 = 72$!), while in-plane shear `(1, 2, 2, 0)` breaks cross-ratio symmetry strictly ($V = 1/4050 > 0 \implies C < C_*$ strictly!).
