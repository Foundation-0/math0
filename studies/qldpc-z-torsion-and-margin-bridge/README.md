# Integral Homological Torsion in Lifted qLDPC Codes and Exact Margin-Stability Bounds

When a binary CSS code is lifted from $\mathbb{F}_2$ to $\mathbb{Z}$, its logical dimension splits into two pieces: a rational Betti rank $k_{\mathbb{Q}}$ and an even-torsion defect $\Delta k = k_{\mathbb{F}_2} - k_{\mathbb{Q}}$ controlled by the Universal Coefficient Theorem. That lift looks immediately promising as a cheap algebraic pre-filter for high-$kd^2/n$ two-block group algebra (2BGA) codes, because every code above $kd^2/n > 12$ in our certified 33-code catalogue carries non-trivial $2$-torsion ($16/16$ against $11/17$ at $kd^2/n \le 12$, with mean $\Delta k = 10$ against $60/17$ and exact two-sided Mann–Whitney $p = 70352/194467185 \approx 3.62 \times 10^{-4}$ on $\Delta k$ after Holm–Bonferroni correction). Testing that signal against matched girth-$6$ null ensembles falsifies the pre-filter hypothesis and exposes the real mechanism underneath: at weight $8$, the augmentation map $\epsilon \colon H_0(X;\mathbb{Z}) \twoheadrightarrow \mathbb{Z}/\gcd(|S_A|,|S_B|)\mathbb{Z}$ forces $2$-torsion whenever $k_{\mathbb{Q}} = 0$ ($40/45$ random nulls, with the remaining $5/45$ also carrying $2$-torsion, giving $45/45$ overall); at weight $6$, once the null ensemble is matched to $k_{\mathbb{F}_2} \ge 8$, the apparent torsion excess vanishes completely ($p_{\mathrm{MW,Holm}} = 1$). Two-torsion is not an independent distance proxy once $k_{\mathbb{F}_2}$ is known, because it is simply the dominant route by which weight-$6$ 2BGA codes push $k_{\mathbb{F}_2}$ above $8$ when $k_{\mathbb{Q}} > 8$ is rare ($0/17$ in the weight-$6$ catalogue and $1/60$ in matched $k_{\mathbb{F}_2} \ge 8$ nulls).

Alongside this homological audit, the same package carries an exact rational comparison of two recent perturbation-stability formulations—`CHALICE` (arXiv:2612.04850, Appendix B.5 Theorem 1) and `ZenMargin` (arXiv:2611.39144, Lemma 1 and Theorem 1)—against the pairwise Wilkinson-tube discriminant distance $\Delta_{\mathrm{margin}} = z_{(1)} - z_{(2)}$. Stripping domain terminology down to bare linear and quadratic inequalities over $\mathbb{Q}$ separates what is structurally identical from where the bounds genuinely diverge, giving exact witnesses for coincidence, bidirectional strict tightness, and failure under asymmetric perturbation operators.

---

## 1. Exact $\mathbb{Z}$-Smith-Normal-Form Torsion Audit of Lifted qLDPC Families

### 1.1 Canonical Integral Lift and Universal Coefficient Split

For any finite group $G$ of order $\ell$ and generator multisets $S_A, S_B \subseteq G$, left multiplication $L_A$ and right multiplication $R_B$ commute identically over $\mathbb{Z}$ because group multiplication is associative ($L_g R_h = R_h L_g$ for all $g, h \in G$, whether $G$ is abelian or not). Setting
$$\partial_1 = [L_A \mid -R_B] \in \mathbb{Z}^{\ell \times 2\ell}, \qquad \partial_2 = \begin{bmatrix} R_B \\ L_A \end{bmatrix} \in \mathbb{Z}^{2\ell \times \ell}$$
yields an exact integral chain complex $\partial_1 \partial_2 = L_A R_B - R_B L_A = 0$ whose mod-$2$ reduction recovers the standard 2BGA CSS checks $H_X = [L_A \mid R_B]$ and $H_Z = [R_B^\top \mid L_A^\top]$ with blocklength $n = 2\ell$. By the Universal Coefficient Theorem over $\mathbb{F}_2$,
$$k_{\mathbb{F}_2} = b_1 + \operatorname{rank}_2 \operatorname{Tor}(H_1(X;\mathbb{Z})) + \operatorname{rank}_2 \operatorname{Tor}(H_0(X;\mathbb{Z})),$$
where $b_1 = k_{\mathbb{Q}} = 2\ell - \operatorname{rank}_{\mathbb{Q}}(\partial_1) - \operatorname{rank}_{\mathbb{Q}}(\partial_2)$ is the rational logical dimension, $\operatorname{Tor}(H_0(X;\mathbb{Z}))$ is given by the invariant factors $>1$ of $\partial_1$, and $\operatorname{Tor}(H_1(X;\mathbb{Z}))$ is given by the invariant factors $>1$ of $\partial_2$.

Every Smith Normal Form in this study is computed with pure integer arithmetic (Markowitz $\pm 1$ unit peeling followed by dense exact integer Smith elimination) and cross-checked by a zero-shared-code independent oracle (`python/hnf_modular_oracle.py`) that rebuilds group multiplication tables from scratch, checks exact $\mathbb{F}_p$-ranks for all $p \in \{2,3,5,7,11,13,17,19,23\}$ plus every torsion prime, recovers full prime-power elementary divisors directly over $\mathbb{Z}/p^e\mathbb{Z}$, and confirms $\mathbb{Q}$-ranks via exact rational RREF on eight representative codes (all five catalogue codes with $n \le 72$ and all three $D_{12}$ witnesses). All $33/33$ catalogue codes, $3/3$ non-abelian $D_{12}$ separation witnesses, and the $231 \times 210$ unimodularly coupled PFL77-profile relation matrix match identically across both implementations.

### 1.2 Representative Catalogue Results

Four of the twelve logical qubits in the Gross $[[144,12,12]]$ code, and eight of the twelve in the abelian $[[288,12,18]]$ code over $\mathbb{Z}_{36} \times \mathbb{Z}_4$, are pure $2$-torsion classes absent over $\mathbb{Q}$. Odd-prime torsion also appears silently in codes whose $\mathbb{F}_2$ dimension shows no Betti jump at all (such as `NA_Z39rt16Z3_234_8_16`, with $\Delta k = 0$ and $\operatorname{Tor}(H_1) \cong \mathbb{Z}_{13}$).

| Code | $n$ | $w$ | $k_{\mathbb{F}_2}$ | $k_{\mathbb{Q}}$ | $\Delta k$ | $d$ | $kd^2/n$ | $\operatorname{Tor}(H_1(X;\mathbb{Z}))$ |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| `IBM_Gross_144_12_12` | 144 | 6 | 12 | 8 | 4 | 12 | $12$ | $\mathbb{Z}_2^2$ |
| `BRAVYI_288_12_18` | 288 | 6 | 12 | 8 | 4 | 18 | $27/2$ | $\mathbb{Z}_4^2$ |
| `BB_Z36xZ4_288_12_18` | 288 | 6 | 12 | 4 | 8 | 18 | $27/2$ | $\mathbb{Z}_2^2 \oplus \mathbb{Z}_4^2$ |
| `NA_Z42rt25Z3_252_10_18` | 252 | 6 | 10 | 4 | 6 | 18 | $90/7$ | $\mathbb{Z}_2^2 \oplus \mathbb{Z}_{14}$ |
| `NA_Z39rt16Z3_234_8_16` | 234 | 6 | 8 | 8 | 0 | 16 | $1024/117$ | $\mathbb{Z}_{13}$ |
| `BB_192_18_14_w8` | 192 | 8 | 18 | 10 | 8 | 14 | $147/8$ | $\mathbb{Z}_2^4$ |
| `BB_180_14_15_w8` | 180 | 8 | 14 | 0 | 14 | 15 | $35/2$ | $\mathbb{Z}_2^6 \oplus \mathbb{Z}_{28}$ |
| `NA_Z15rt4Z6_180_12_15_w8` | 180 | 8 | 12 | 0 | 12 | 15 | $15$ | $\mathbb{Z}_2^5 \oplus \mathbb{Z}_{28}$ |
| `NA_F21_42_4_asym` | 42 | 7 | 4 | 0 | 4 | $3\text{ vs }4$ | $6/7$ | $\mathbb{Z}_2^2$ |

### 1.3 Hypothesis Tests Against Matched Null Ensembles (Exact $\mathbb{Q}$ Mann–Whitney U + Holm–Bonferroni)

All six pre-specified comparisons are evaluated with exact combinatorial Mann–Whitney U dynamic programming in $\mathbb{Q}$ (accounting for ties exactly), exact rational Holm–Bonferroni step-down across the six-test family, and an independent seeded permutation check ($B = 2000$):

| Test | Comparison ($n_1$ vs $n_2$) | Mean 1 | Mean 2 | Exact $p_{\mathrm{MW}}$ | $p_{\mathrm{MW,Holm}}$ | $p_{\mathrm{perm,Holm}}$ | Verdict |
|---|---|---:|---:|---:|---:|---:|---|
| `H1` | Catalogue $kd^2/n > 12$ ($16$) vs $\le 12$ ($17$), $\Delta k$ | $10$ | $60/17$ ($3.5294$) | $35176/583401555$ ($6.03\times 10^{-5}$) | $70352/194467185$ ($3.62\times 10^{-4}$) | $2/667$ ($3.00\times 10^{-3}$) | Confounded raw enrichment |
| `H2` | Catalogue $kd^2/n > 12$ ($16$) vs $\le 12$ ($17$), odd torsion | $3/8$ | $3/17$ | $1163/4495$ ($0.2587$) | $1$ | $1$ | No signal |
| `H3` | Weight-$6$ frontier $kd^2/n \ge 12$ ($7$) vs girth-$6$ $k>0$ nulls ($60$), $\Delta k$ | $44/7$ ($6.2857$) | $8/5$ ($1.6000$) | $277/3506646$ ($7.90\times 10^{-5}$) | $1385/3506646$ ($3.95\times 10^{-4}$) | $5/667$ ($7.50\times 10^{-3}$) | Tracks $k_{\mathbb{F}_2}$ gap |
| `H4` | Weight-$6$ frontier ($7$) vs girth-$6$ $k_{\mathbb{F}_2} \ge 8$ nulls ($60$), $\Delta k$ | $44/7$ ($6.2857$) | $77/15$ ($5.1333$) | $37086493/66896016$ ($0.5544$) | $1$ | $1$ | **Falsified** once $k_{\mathbb{F}_2}$ controlled |
| `H5` | Weight-$6$ frontier ($7$) vs girth-$6$ $k_{\mathbb{F}_2} \ge 8$ nulls ($60$), $\Delta k / k_{\mathbb{F}_2}$ | $58/105$ ($0.5524$) | $37/60$ ($0.6167$) | $84722815/144941368$ ($0.5845$) | $1$ | $1$ | **Falsified** once $k_{\mathbb{F}_2}$ controlled |
| `H6` | Weight-$8$ $kd^2/n > 12$ ($11$) vs girth-$6$ $k>0$ nulls ($45$), has $2$-torsion | $1$ | $1$ | $1$ | $1$ | $1$ | **Falsified** (forced by augmentation) |

Three structural theorems account for these outcomes:

1. **Augmentation-Torsion Obstruction (explaining `H6`):** Summing rows of $\partial_1 = [L_A \mid -R_B]$ induces a surjection $\epsilon \colon H_0(X;\mathbb{Z}) \twoheadrightarrow \mathbb{Z}/\gcd(|S_A|,|S_B|)\mathbb{Z}$. Whenever $b_0 = 0$ (equivalently $k_{\mathbb{Q}} = 0$ for balanced 2BGA blocks), the largest invariant factor of $\partial_1$ is divisible by $\gcd(|S_A|,|S_B|)$. For balanced weight-$8$ codes ($|S_A| = |S_B| = 4$), $4 \mid s_{\max}$ is algebraically automatic whenever $k_{\mathbb{Q}} = 0$, driving $2$-torsion incidence to $45/45$ even in unoptimised girth-$6$ nulls.
2. **Abelian Unimodular Symmetry and Non-Abelian Double Separation:** If $G$ is abelian, the group-inversion permutation matrix $J_{x, x^{-1}} = 1$ conjugates $L_A$ to $L_A^\top$ and $R_B$ to $R_B^\top$, making $\partial_1$ and $\partial_2^\top$ unimodularly equivalent over $\mathbb{Z}$; hence $\operatorname{Tor}(H_0(X;\mathbb{Z})) \cong \operatorname{Tor}(H_1(X;\mathbb{Z}))$ holds universally across abelian 2BGA codes. In non-abelian groups, torsion asymmetry and $X$/$Z$ distance asymmetry are logically independent in both directions:
   - `NA_F21_42_4_asym` ($F_{21}$, $n = 42$) exhibits $d_X = 3 \neq 4 = d_Z$ while $\operatorname{Tor}(H_0) = \operatorname{Tor}(H_1) = \mathbb{Z}_2^2$.
   - Three explicit $D_{12}$ ($n = 48$) codes—`NA_D12_48_4_tor_0_vs_3` ($H_0 = 0$ vs $H_1 = \mathbb{Z}_3$, $d_X = d_Z = 2$), `NA_D12_48_10_tor_6_vs_2` ($H_0 = \mathbb{Z}_6$ vs $H_1 = \mathbb{Z}_2$, $d_X = d_Z = 2$), and `NA_D12_48_10_tor_8_vs_4` ($H_0 = \mathbb{Z}_2^3 \oplus \mathbb{Z}_8$ vs $H_1 = \mathbb{Z}_2^3 \oplus \mathbb{Z}_4$, $d_X = d_Z = 4$)—have strictly asymmetric integral torsion while preserving exact CSS distance symmetry $d_X = d_Z$.
3. **Exact Structural Bridge to `arXiv:2612.10466` (PFL77 Mother Complex):** In Lin et al. (arXiv:2612.10466, Equations 23–24), integral torsion enters not at the binary CSS chain complex ($p = 2$), but in the mother pairing complex $K$ whose homology is $H_1(K;\mathbb{Z}) \cong \mathbb{Z}^2 \oplus \mathbb{Z}_{23}^2$, producing a prime-$23$ jump $\dim_{\mathbb{F}_p} \operatorname{Hom}(H_1(K;\mathbb{Z}),\mathbb{F}_p) = 2$ for $p \in \{2,3,5,7,11,13,17,19\}$ versus $4$ at $p = 23$. Our explicit $231 \times 210$ unimodularly coupled integral relation matrix reproduces that full invariant-factor profile (`206` unit factors, torsion `[23, 23]`, free rank `2`) and passes the independent $\mathbb{Z}/23^3\mathbb{Z}$ modular oracle. The exact shared operator across both settings is the Universal Coefficient $\operatorname{Tor}_p$ jump; the complexes and primes are distinct.

---

## 2. Exact-Operator Bridge: `CHALICE`, `ZenMargin`, and Wilkinson-Tube $\Delta_{\mathrm{margin}}$

`python/margin_stability_bridge.py` strips domain vocabulary from `CHALICE` (arXiv:2612.04850, Appendix B.5 Theorem 1, Equations C.5.1–C.5.3) and `ZenMargin` (arXiv:2611.39144, Lemma 1 and Theorem 1(a)–(b)) to compare their exact rational inequalities against the pairwise logit-margin Wilkinson-tube discriminant $\Delta_{\mathrm{margin}}(z) = z_{(1)} - z_{(2)}$.

### 2.1 `CHALICE` Quadratic Surrogate vs Wilkinson-Tube Bounds

For an exact quadratic move objective $\Delta F_P(d) = 2 d^\top r_s + d^\top P d$, a surrogate $\widetilde{\Delta F}(d) = 2 d^\top r_s + d^\top \widetilde{P} d$ with symmetric error $E = P - \widetilde{P}$, and an active-set move $d = (d_A, 0)$ supported on $A$, exact cancellation of the linear term gives
$$\Delta F_P(d) - \widetilde{\Delta F}(d) = d_A^\top E_{AA} d_A.$$
Comparing $|d_A^\top E_{AA} d_A|$ against the surrogate margin to threshold $m_{\mathrm{sur}} = -\varepsilon - \widetilde{\Delta F}(d)$ produces the same scalar tube structure as a Wilkinson-tube discriminant certificate, while the spectral bound $\|E_{AA}\|_2 \|d_A\|_2^2$ and the coordinate-absolute / Gershgorin bound $\sum_{i,j} |E_{ij}|\,|d_i|\,|d_j|$ are **strictly incomparable** in general:

- **Sharp spectral coincidence:** On $E_{AA} = \begin{pmatrix}3 & 4\\ 4 & -3\end{pmatrix}$ ($\|E_{AA}\|_2 = 5$) and its top eigenvector $v = (2, 1)$, the exact quadratic error $|v^\top E_{AA} v|$ and the spectral bound $\|E_{AA}\|_2 \|v\|_2^2$ coincide at $25$.
- **Spectral strictly beats coordinate-absolute / Gershgorin:** On the same $E_{AA} = \begin{pmatrix}3 & 4\\ 4 & -3\end{pmatrix}$ and $d_A = (1, 1)$ with threshold $\varepsilon = 1$, $\widetilde{\Delta F}(d) = -12$, $\Delta F_P(d) = -4$, and surrogate margin $m_{\mathrm{sur}} = 11$, exact error is $8$ and the spectral bound is $5 \cdot 2 = 10 < 11$ (certifying safe acceptance), whereas coordinate-absolute and Gershgorin both give $14 > 11$ (leaving the move ambiguous).
- **Coordinate-absolute strictly beats spectral:** On $E_{\mathrm{diag}} = \operatorname{diag}(10, 1)$ and $d = (1, 5)$, exact error and coordinate-absolute coincide at $35$, while the spectral bound inflates to $10 \cdot 26 = 260$.
- **Asymmetric spectral-radius trap:** For $E_{\mathrm{asym}} = \begin{pmatrix}0 & 4\\ 0 & 0\end{pmatrix}$ and $d_A = (1, 1)$, the spectral radius is $\rho(E_{\mathrm{asym}}) = 0$ (an unsound lower miss against the true quadratic error $4$), whereas the symmetrised operator norm $\|(E_{\mathrm{asym}} + E_{\mathrm{asym}}^\top)/2\|_2 = 2$ yields the tight sound bound $2\|d_A\|_2^2 = 4$.
- **Acceptance/rejection witnesses:** Explicit rational witnesses verify both a naive-surrogate false accept caught by the CHALICE upper bound ($\widetilde{\Delta F} = -4 < -1$ with exact $\Delta F_P = +1 \ge -1$) and a safe reject certified by the lower bound ($\widetilde{\Delta F} = +7$, lower bound $+2 \ge -1$).

### 2.2 `ZenMargin` Logit-Margin Criterion vs Uniform Wilkinson Tube

For scores $s \in \mathbb{Q}^V$ with top entry $s_{\max} = s_{j^*}$, runner-up gap $\Delta_{\mathrm{margin}} = s_{(1)} - s_{(2)}$, and perturbation $\eta = \tilde{s} - s$, `ZenMargin` Theorem 1(a) defines the gap-damped overshoot
$$\varepsilon_+ = \max_k \bigl(\eta_k - (s_{\max} - s_k)\bigr) = \max_k (s_k + \eta_k) - s_{\max}$$
and replaces the uniform Wilkinson-tube sufficient condition $2\|\eta\|_\infty < \Delta_{\mathrm{margin}}$ with the exact retention certificate $\varepsilon_+ - \eta_{j^*} \le \Delta$ for shortlist slack $\Delta \ge 0$. Every regime separates cleanly over $\mathbb{Q}$:

- **Exact equivalence at $\Delta = 0$:** Strict argmax preservation ($s_{j^*} + \eta_{j^*} > s_k + \eta_k$ for all $k \neq j^*$) is algebraically identical to $\max_{k \neq j^*} [(\eta_k - \eta_{j^*}) - (s_{j^*} - s_k)] < 0$, while $\varepsilon_+ - \eta_{j^*} \le 0$ is exact non-strict argmax preservation.
- **DC-offset gauge invariance:** Adding $\eta = (1000, 1000, 1000)$ to $s = (10, 7, 3)$ ($\Delta_{\mathrm{margin}} = 3$) cancels identically in $\varepsilon_+ - \eta_{j^*} = 0$, while the naive uniform bound $2\|\eta\|_\infty = 2000$ (and $2\|\eta\|_2^2 = 6\times 10^6$) fails completely.
- **Far-distractor absorption:** On $s = (10, 9, 0)$ ($\Delta_{\mathrm{margin}} = 1$) with $\eta = (0, 0, 8)$, the perturbed far distractor remains below $s_{\max}$ so $\varepsilon_+ = 0$, whereas $2\|\eta\|_\infty = 16$ fails.
- **Two-tier retention ($\Delta = 2$):** On $s = (10, 9, 2)$ ($\Delta_{\mathrm{margin}} = 1$) with $\eta = (0, 2, 0)$, the single-shot argmax flips ($10$ vs $11$), yet $\varepsilon_+ - \eta_{j^*} = 1 \le 2 = \Delta$ retains $\{0, 1\}$ and keeps the true top candidate $j^* = 0$ in the shortlist.
- **Adversarial small-$\ell_2$ flip in $\mathbb{Q}^{100}$:** With $\Delta_{\mathrm{margin}} = 1/1000$, a two-coordinate perturbation of squared norm $\|\eta\|_2^2 = 1/500000$ ($\mathrm{RMS}^2 = 1/5\times 10^7$) flips the argmax ($\varepsilon_+ - \eta_{j^*} = 1/1000 > 0$), confirming why global RMS or $\ell_2$ error cannot substitute for a margin-aware pairwise bound.
- **Lemma 1 strict superset chain and exact $N_{\mathrm{eff}}(\lambda)$:** Explicit rational scores across two warp rows and four two-key stages ($\Delta = 2$) verify the strict inclusion chain $\widetilde{\mathcal{R}}^{\text{key-global}} \subsetneq \widetilde{\mathcal{R}}^{\text{stage-global}} \subsetneq \widetilde{\mathcal{R}}^{\text{online}} \subsetneq \widetilde{\mathcal{R}}^{\text{warp-online}}$ of cardinalities $[3, 4, 6, 8]$, together with exact rational effective-branching values $N_{\mathrm{eff}}(1) = 2$, $N_{\mathrm{eff}}(2) = 43/32$, $N_{\mathrm{eff}}(3) = 293/256$, $N_{\mathrm{eff}}(4) = 2185/2048$ (each bounded by $1/p_{\max} = 2$).

---

## 3. Scope, Novelty, and Limitations

- **Attribution and novelty accounting:** The PFL77 pairing-complex torsion phenomenon is due to Lin et al. (arXiv:2612.10466); the quadratic surrogate-error theorem is due to `CHALICE` (arXiv:2612.04850); the margin-retained shortlist inequalities are due to `ZenMargin` (arXiv:2611.39144). Here we contribute (i) an exact, independently cross-checked $\mathbb{Z}$-SNF torsion audit over $33$ certified 2BGA codes and $165$ matched girth-$6$ nulls showing that binary $2$-torsion fails as a $kd^2/n$ pre-filter once $k_{\mathbb{F}_2}$ and the augmentation ideal are controlled, (ii) the explicit abelian unimodular symmetry proof and non-abelian $D_{12}$ / $F_{21}$ double-separation witnesses between torsion asymmetry and $X$/$Z$ distance asymmetry, and (iii) exact rational counterexamples and coincidence certificates mapping `CHALICE` and `ZenMargin` directly onto the Wilkinson-tube discriminant operator.
- **Finite-sample and witness scope:** Matched null ensembles (`N = 60`, `60`, `45`) are deterministic finite samples over our fixed small-group 2BGA search space (`w = 6` and `w = 8`, girth $6$); the exact combinatorial Mann–Whitney $p$-values are exact for these finite samples, not asymptotic claims over arbitrary infinite LDPC families. The $231 \times 210$ PFL77 witness (`build_pfl77_pairing_witness`) is an explicit unimodularly coupled integral relation matrix realising the reported $\mathbb{Z}^2 \oplus \mathbb{Z}_{23}^2$ homology profile of arXiv:2612.10466 Eq. (23)–(24) to test prime-$23$ recovery across both solvers, rather than a direct simplicial reconstruction of the 77-vertex complex itself. Exact CSS distances are recomputed directly by `verify_all.py` for $n \le 48$ (the three small catalogue codes and all three $D_{12}$ witnesses), while distances for $n \ge 72$ are taken as certified inputs from the 2BGA catalogue.
- **Zero floats, zero external dependencies:** Every computation uses Python standard-library `int` and `fractions.Fraction` only, with zero floating-point arithmetic and zero bare `assert` statements.

---

## 4. Reproducing and Auditing

Run the self-contained verification script from the repository root:

```bash
bash studies/qldpc-z-torsion-and-margin-bridge/check.sh
```

`check.sh` executes:
1. 3-mode isolated Python parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on `python/verify_all.py` (verifying byte-identical stdout, static AST zero-float / zero-bare-assert / zero-CRLF checks, all $33$ catalogue codes, $3$ $D_{12}$ separation witnesses, PFL77 witness, $165$ matched nulls, $6$ exact Mann–Whitney + Holm–Bonferroni tests, independent zero-shared-code $\mathbb{F}_p$ / $\mathbb{Z}/p^e\mathbb{Z}$ / $\mathbb{Q}$-RREF oracle, and the `CHALICE` / `ZenMargin` / Wilkinson-tube bridge).
2. 3-mode isolated Python parity on `tests/test_mutations.py` (`20/20` adversarial mutants killed, including $\mathbb{Z}/2^e\mathbb{Z}$ exponent tampering invisible mod $2$, brute-force $\binom{10}{4}$ Mann–Whitney tie verification, Holm monotonicity, asymmetric spectral-radius traps, and checksum tamper rejection).
3. `sha256sum -c SHA256SUMS` over every tracked file in the study directory.
