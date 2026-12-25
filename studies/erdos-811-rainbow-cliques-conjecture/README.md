# Erdős Problem #811: Complete Resolution of the Axenovich–Clemen Conjecture

**Status.** Formally verified in Lean 4 (kernel-checked, no `sorry`/custom axioms/`native_decide`) with an exact-arithmetic Python cross-check; **not peer reviewed**, and no human has independently reviewed the argument or the Lean statements. A public Lean development of the same conjecture by a third party predates this one (see Prior art).

Every complete graph $K_q$ with $q \ge 4$ fails the balanced rainbow property of Erdős Problem #811. Explicitly, with $m = \binom{q}{2}$, there exists a base order $N \in \{m + 1, 2m + 1\}$ satisfying $N \equiv 1 \pmod m$ such that for every $k \ge 1$ the complete graph $K_{N^k}$ admits a balanced $m$-edge-colouring containing no rainbow copy of $K_q$.

This settles the open conjecture of Axenovich and Clemen (`erdos_811.variants.cliques_conjecture` in `FormalConjectures/ErdosProblems/811.lean`, `[category research open, AMS 5]`), which was previously open for infinitely many $q$ — including every $q \equiv 0, 1 \pmod 4$ with $q - 1$ a prime power ($q = 5, 8, 9, 12, 17, 20, 24, 28, \dots$), where Singer's perfect difference sets block the difference-colouring construction of Axenovich and Clemen (Lemma 4.1).

## Prior art and exact scope

Following Erdős's question on which graphs $H$ appear as rainbow subgraphs in every balanced $e(H)$-colouring of $K_n$ for sufficiently large $n \equiv 1 \pmod{e(H)}$:

- **Clemen and Wagner (2023)** settled $q = 4$ by exhibiting a balanced $6$-colouring of $K_{13}$ avoiding rainbow $K_4$ and lifting it via lexicographic powers to $K_{13^k}$.
- **Axenovich and Clemen (Theorems 1.2, 1.4, and 3.3)** proved two complementary results:
  1. Via the cyclic $1$-factorisation on $K_{m+1}$ (Theorem 3.3, clique bound $p = \lfloor\sqrt{\ell} + 7/2\rfloor$), they settled all $q \ge 10$ with $q \equiv 2, 3 \pmod 4$ (Theorem 1.4), stating without proof that the argument extends to $q = 6, 7$.
  2. Via a difference colouring on $K_{q^2 - q + 1}$ (Lemma 4.1) combined with Peluse's theorem (2021) on the density of perfect difference sets, they proved (Theorem 1.2) that $K_q$ fails the rainbow property for all but $(1 + o(1)) N / \log N$ values $q \le N$, covering every $q$ for which $\mathbb{Z}_{q^2 - q + 1}$ admits no perfect difference set of size $q$ (in particular $q = 13, 16$ via computational verification of the Prime Power Conjecture up to $2 \cdot 10^9$). This route necessarily fails whenever $q - 1$ is a prime power, where Singer's construction yields a perfect difference set in $\mathbb{Z}_{q^2 - q + 1}$ ($q = 5, 8, 9, 12, 17, 20, 24, \dots$), and leaves unverified values beyond the computational range open.

- **Independent Lean development (KitaKen1, 2026).** The public repository [github.com/KitaKen1/erdos-811-lean](https://github.com/KitaKen1/erdos-811-lean) (public since 2026-09-15) states a Lean proof of the same all-cliques statement for every $q \ge 4$, including a ten-colouring of $K_{21}$ with a compact finite certificate for $q = 5$ and arguments for $q = 6, 7$. We have only read that repository's summary and dates and have **not** re-run or audited its code, so we make no claim about its completeness or about priority over it.

What this study contributes, independently of that repository: a self-contained Mathlib-only development with the two-layer Fourier route for $q \ge 12$ (including all $q \equiv 0, 1 \pmod 4$ on the base order $N = 2m + 1 = q^2 - q + 1$, which works even when perfect difference sets exist), the 3-AP excess count giving the tightened odd-$m$ threshold $p^2 - 3p \ge \ell$ (covering $q = 6, 7$), pure-`Init` kernel certificates for $q \in \{4, 5, 8, 9\}$, and packaged proofs of all five `erdos_811.variants.*` statements. Overlap with the above repository for $q = 5, 6, 7$ is expected; no first-proof claim is made.

**References.**
- Clemen and Wagner (2023): the $q = 4$ case, balanced colouring of $K_{13}$ and lexicographic powers.
- Axenovich and Clemen: [arXiv:2209.13867](https://arxiv.org/abs/2209.13867) (Theorems 1.2, 1.4, 3.3; Lemma 4.1; Conjecture 4.2).
- Clemen and Wagner: [arXiv:2303.15476](https://arxiv.org/abs/2303.15476).
- Peluse, Math. Ann. 380 (2021), 1387–1425 (density of perfect difference sets).
- Upstream statements: `FormalConjectures/ErdosProblems/811.lean` in google-deepmind/formal-conjectures. This file does not exist at the commit this repository pins (`c77fdd44`), so the verbatim definitions were taken from a later upstream revision; the study imports only Mathlib.

## Proof architecture

Each integer $q \ge 4$ is assigned an explicit balanced $m$-colouring of a base complete graph $K_N$ ($N \equiv 1 \pmod m$, $m = \binom{q}{2}$) avoiding rainbow $K_q$, then lifted to $K_{N^k}$ ($k \ge 1$) by the lexicographic power blow-up (`Erdos811Blowup.lean`):

| Regime | $m = \binom{q}{2}$ | Base graph & construction | Method | Module |
| --- | --- | --- | --- | --- |
| $q \ge 6,\; q \equiv 2, 3 \pmod 4$ | odd | $K_{m+1}$, $1$-layer cyclic sum colouring | 3-AP excess count ($\ell \le p^2 - 3p$) | `Erdos811OddSum.lean` |
| $q = 4$ | $6$ | $K_{13}$, explicit $2$-regular $6$-colouring | Pure-`Init` kernel refutation tree (30 nodes) | `Erdos811CertCore.lean`, `Erdos811FiniteCases.lean` |
| $q = 5$ | $10$ | $K_{21}$, explicit $2$-regular $10$-colouring | Pure-`Init` kernel refutation tree (254 nodes) | `Erdos811CertCore.lean`, `Erdos811FiniteCases.lean` |
| $q = 8$ | $28$ | $K_{57}$, two-layer colouring $C_{28, 7}$ | Symmetry reduction ($5$ orbit reps) + kernel tree (970 nodes) | `Erdos811CertCore.lean`, `Erdos811FiniteCases.lean` |
| $q = 9$ | $36$ | $K_{73}$, two-layer colouring $C_{36, 9}$ | Symmetry reduction ($8$ orbit reps) + kernel tree (3,386 nodes) | `Erdos811CertCore.lean`, `Erdos811FiniteCases.lean` |
| $q \in \{12, 13\}$ | $66, 78$ ($\equiv 2 \bmod 4$) | $K_{2m+1}$, two-layer colouring $C_{m, m/2}$ | Trig-free Fourier obstruction ($\alpha = 1$, works for all $q \ge 10$) | `Erdos811TrigFree.lean`, `Erdos811EvenTwoLayer.lean` |
| $q \ge 16,\; q \equiv 0, 1 \pmod 4$ | even | $K_{2m+1}$, two-layer colouring $C_{m, 1}$ | Trig-free Fourier obstruction ($\alpha = 4/3$, degree-2 cosine majorant) | `Erdos811TrigFree.lean`, `Erdos811EvenTwoLayer.lean` |

### Key mathematical ingredients

1. **Two-layer cyclic sum colouring $C_{m, s_1}$ on $K_{2m+1}$.** For any even $m \ge 2$ and odd shift $s_1 \in \mathbb{N}$, take $V = (\mathbb{Z}/m\mathbb{Z} \times \{0, 1\}) \sqcup \{\infty\}$ with colours $x + y$ on layer $0$ and cross-layer edges, $x + y + s_1$ on layer $1$, $2x$ from $(x, 0)$ to $\infty$, and $2y + s_1$ from $(y, 1)$ to $\infty$. Because $s_1$ is odd, even colours split their two apex incidences across antipodal pairs in layer $0$ and odd colours across antipodal pairs in layer $1$, giving exact degree-$2$ balance at every vertex.
2. **Exact convolution identity and antipodal bound.** For any rainbow $K_q$ with layer indicators $\mathbf{1}_A, \mathbf{1}_B$ and apex indicator $\varepsilon \in \{0, 1\}$, every colour $c \in \mathbb{Z}/m\mathbb{Z}$ appears on a unique unordered edge, giving
   $$(\mathbf{1}_A * \mathbf{1}_A)(c) + 2(\mathbf{1}_A * \mathbf{1}_B)(c) + (\mathbf{1}_B * \mathbf{1}_B)(c - s_1) = 2 + (1 - 2\varepsilon) D(c),$$
   where $D(c) = \operatorname{diag}_A(c) + \operatorname{diag}_B(c) \in \{0, 1, 2\}$. Rainbow distinctness forbids $D(c) = 2$ when $\varepsilon = 1$, and allows at most one even and one odd $c$ with $D(c) = 2$ when $\varepsilon = 0$, giving $\sum_c D(c)^2 \le (q - \varepsilon) + 4(1 - \varepsilon)$.
3. **Trigonometry-free polynomial Fourier obstruction.** Passing to the discrete Fourier transform on $\mathbb{Z}/m\mathbb{Z}$ with $z_r = e_m(r s_1) = (C_r + i S_r)^2$ ($C_r^2 + S_r^2 = 1$, $0 \le S_r \le 1$), the reverse-triangle inequality is proved directly by the exact sum-of-squares polynomial identity (`Erdos811TrigFree.dagger_sq`)
   $$4(1 - S)|Q|^2 - G^2 = 4S(1 - S)\bigl(|u|^2 - |v|^2 + 2(C\operatorname{Im}(u\bar{v}) + S\operatorname{Re}(u\bar{v}))\bigr)^2 \ge 0.$$
   For $s_1 = m/2$ ($m \equiv 2 \pmod 4$, covering $q = 12, 13$), $2 S_r = 1 - \operatorname{Re} z_r$ is exact. For general even $m$ with $s_1 = 1$ ($q \ge 16$), $2 S_r$ is majorised pointwise by the degree-2 rational cosine polynomial $W_r = \frac{4}{3} - \frac{7}{9}\operatorname{Re} z_r - \frac{1}{9}\operatorname{Re} z_r^2$, whose excess factors as $\frac{2}{9}(2S - 1)^2(S + 2)(1 - S) \ge 0$. Combining weighted Parseval with $4(1 - S_r) \le 2(1 + \operatorname{Re} z_r)$ and Cauchy–Schwarz yields cleared-denominator polynomial contradictions for all $q \ge 10$ ($s_1 = m/2$) and $q \ge 16$ ($s_1 = 1$).
4. **3-AP excess count for odd $m$.** In the $1$-layer cyclic sum colouring on $K_{\ell+1}$ ($\ell$ odd), any rainbow $K_p$ either contains $\infty$ (forbidding 3-term arithmetic progressions in $A$ and forcing $p(p-1) - 2(p-1) \le \ell - 1$) or avoids $\infty$ (injecting every non-representative difference pair into ordered 3-APs in $A$, of which there are at most $2p$, forcing $p(p-1) - (\ell - 1) \le 2p$). Both cases contradict $\ell \le p^2 - 3p$, strengthening Axenovich–Clemen Theorem 3.3 and resolving all odd-$m$ cliques $q \ge 6$ uniformly.
5. **Pure-`Init` kernel certificates for $q \in \{4, 5, 8, 9\}$.** Colour-driven MRV exact-cover refutation trees for $K_4$ on $K_{13}$, $K_5$ on $K_{21}$, $K_8$ on $C_{28, 7}$ ($5$ symmetrised orbit representatives under layer-swap, translation, and the $6$-element unit subgroup fixing $7 \bmod 28$), and $K_9$ on $C_{36, 9}$ ($8$ symmetrised orbit representatives under layer-swap, translation, and the $6$-element unit subgroup fixing $9 \bmod 36$) are verified purely inside the Lean 4.36.0 kernel via `decide +kernel` with zero `native_decide`.

## Headline Lean 4 theorems

All public theorems live in namespace `Erdos811` (and kernel certificates in `Erdos811CertCore`):

- `Erdos811.erdos_811_variants_cliques_conjecture` — verbatim resolution of `erdos_811.variants.cliques_conjecture` ($\forall q \ge 4,\; \neg \operatorname{HasRainbowProperty} K_q$).
- `Erdos811.exists_balanced_power_family_avoiding_rainbow_clique` — explicit $N \in \{m + 1, 2m + 1\}$ power family $K_{N^k}$ avoiding rainbow $K_q$ for every $q \ge 4$ and $k \ge 1$.
- `Erdos811.erdos_811_variants_clemen_wagner` — verbatim statement of Clemen–Wagner ($K_{13^k}$ avoiding rainbow $K_4$).
- `Erdos811.erdos_811_variants_k4` — verbatim statement of `erdos_811.variants.k4`.
- `Erdos811.erdos_811_variants_cliques` — verbatim statement of Axenovich–Clemen Theorem 1.4.
- `Erdos811.erdos_811_variants_axenovich_clemen` — verbatim statement of Axenovich–Clemen Theorem 3.3.
- `Erdos811.axenovich_clemen_strengthened` — tightened bound $p^2 - 3p \ge \ell$ for all odd $\ell \ge 3$, $k \ge 1$, $p \ge 4$.
- `Erdos811.not_hasRainbowProperty_k5`, `not_hasRainbowProperty_k8`, `not_hasRainbowProperty_k9`, `not_hasRainbowProperty_odd_m`, `not_hasRainbowProperty_even_m_ge_12`.

## Verification instructions

All Lean files target `leanprover/lean4:v4.36.0` with Mathlib `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`), compiled under `-DwarningAsError=true`, with zero `sorry`, zero custom `axiom`, zero `native_decide`, and zero `partial`.

```bash
# Build all Lean modules and verify axiom footprint
lake build
lake env lean CheckAxioms.lean

# Standalone kernel replay via leanchecker
lake env leanchecker -v Erdos811CertCore
lake env leanchecker --fresh Erdos811CertCore
lake env leanchecker -v Erdos811CliquesConjecture

# CI: .github/workflows/erdos-811-rainbow-cliques-ci.yml runs the three Python modes on 3.11-3.13, lake build and CheckAxioms.
# Independent exact-arithmetic Python verification (3x flag invariance;
# run from the study directory, as it reads Erdos811CertCore.lean alongside itself)
python3 -I -B verify_erdos811.py
python3 -I -O -B verify_erdos811.py
python3 -I -B -W error verify_erdos811.py
```

Every headline theorem depends exclusively on `[propext, Classical.choice, Quot.sound]`, and every pure-`Init` certificate theorem in `Erdos811CertCore` depends only on `[propext]`.
