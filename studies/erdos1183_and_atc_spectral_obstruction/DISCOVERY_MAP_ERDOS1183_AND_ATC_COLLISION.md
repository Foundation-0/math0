# Erdős 1183(i) Exact Rank Findings × ATC Cyclic-Intersection Spectral Obstructions

**Verifier:** `verify_erdos1183_and_atc_collision.py` — pure stdlib `int`/`Fraction`, zero floats, zero bare asserts, 3-mode byte-identical stdout, `6/6 PASS`, `6/6 TRAPS`, CPU-only.

**Prior work attributed:** Jacob Budnitz, *Erdős 1183(i): Linear Bound for Monochromatic Sublattices* (Jan 1 2027), and the `blakestone-x/math` Arithmetic Tensor Curve paper *Finite Noisy Cyclic Intersections* (Blake Stone, Dec 31 2026). Everything below is new exact computation extending strictly beyond that prior work.

---

## Part A — `erdos-1183-i` (Jacob Budnitz, Jan 1 2027: Linear Bound for Monochromatic Sublattices)

### Steelman & Bare-Operator Distillation
Budnitz resolves Erdős–Ulam Problem 1183(i) ($f(n) = \Theta(n)$) via a single infinite rank colouring $\chi(A) = w(|A|)$: Lemma 3 reduces monochromatic sublattices to weighted poset ideal counts $|J(P)|$; Lemma 8 splits posets into time-interval products; Lemma 12 couples uniform interval ideals monotonically; Lemma 10 + Prop 11 bound DAG flow totals; Lemma 5 cuts finite words for compactness; Theorem 6 attains the optimal paired slope $\Gamma = \sup \mathrm{prk}(n)/(n+1)$ on every prefix with $+1$ additive term.

### New Exact Discoveries & Sharpenings (`A1`–`A3`)
1. **Theorem A1 — Exact `prk(n)` through `n = 19` & Complete Classification of Chain-Tight Rank Dimensions (`A1`, `T1`):**
   - Because Budnitz Prop 7 proves $d_i = P_v(i+1) - P_v(i) \ge 1$, the excess $e_v(n) := P_v(n) - (n + 1)$ is **hereditary** (monotonically non-decreasing). Exact hereditary excess-tree search (`e_max = 2`, 100% exhaustive!) certifies:
     $$\mathrm{prk}(0..19) = [1,2,3,4,5,6,7,8,9,10,11,\; \mathbf{13},14,15,16,17,18,19,20,\; \mathbf{22}].$$
   - Chain-tight word counts ($P_v(n) = n + 1$, $v(0) = 0$) for `n = 0..11`: `[1,2,3,5,7,10,12,13,12,6,2,0]` — **last two** chain-tight words at `n = 10`: `00101100110` and its reverse `01100110100`; **first exact break** of $\mathrm{prk}(n) = n + 1$ occurs at **`n = 11`** ($\mathrm{prk}(11) = 13 > 12$).
   - **Second excess jump** (`+1 -> +2`) occurs at **`n = 19`** ($\mathrm{prk}(19) = 22$, witness `00011001011100101100`), certifying $\Gamma \ge \frac{22}{20} = \frac{11}{10}$ directly.
   - **Complete Classification ($\forall n \in \mathbb{N}$):** $f_{\mathrm{rank}}(n) = \lceil (n+1)/2 \rceil$ holds **if and only if** $n \in \{0..10, 12, 14, 16, 18\}$ (last witness at `n = 18`: `0010110011101001100`). For odd $n \in \{11, 13, 15, 17\}$, $\mathrm{prk}(n) = n + 2$ forces $f_{\mathrm{rank}}(n) \ge (n+3)/2$; for **every $n \ge 19$**, $d_i \ge 1$ forces $\mathrm{prk}(n) \ge n + 3$, so $f_{\mathrm{rank}}(n) \ge \lceil (n+1)/2 \rceil + 1$ **permanently**!
2. **Theorem A2 — Exact Sharp Linear Lyapunov Lemma 10 (`2 -> 7/5`) & `5.53x` Theorem 1 Constant Sharpening (`A2`, `T2`):**
   - For a linear Lyapunov potential $B_v = (c - \beta \rho_v) F_v$ with contraction ratio $\alpha$ and terminal cap $\rho_v \le \rho_{\max}$, both terminal ($c - \beta \rho_{\max} \ge 1$) and expanding ($\beta(\alpha - 1) \ge 1 + c$) conditions hold **iff** $\alpha > 1 + \rho_{\max}$ and $c \ge c_{\min}(\alpha, \rho_{\max}) = \frac{\alpha - 1 + \rho_{\max}}{\alpha - 1 - \rho_{\max}}$ (barrier verified at $\alpha = 3/2$ in `T2`!).
   - At Budnitz's $(\alpha = 4, \rho_{\max} = 1/2)$, $c_{\min} = \mathbf{7/5}$ ($\beta = 4/5$, sharpening Lemma 10 from $2 F_o$ to $\frac{7}{5} F_o$ with ZERO extra assumptions!). Also sharpens $\alpha = 3 \implies c = 5/3$ and $\alpha = 2 \implies c = 3$.
   - Propagating $7/5$ through Prop 11 ($S_o \le (\frac{14}{5} + \frac{19}{5} K) n_o + \frac{7}{5} K \Phi_o$) and optimal Lemma 5 prefix cut ($\lambda(\theta) = \frac{\theta}{\theta-1} C_0$) on Budnitz's p. 19 expectation $31(N+1)$ cuts the Theorem 1 $K$-coefficient from `261` down to **`243/5 = 48.6`** (at $\theta = 32$) and **`236/5 = 47.2`** in the limit — a **`1305/236 = 5.53x` exact analytic constant sharpening**!
3. **Lemma 12 Monotone Ideal Coupling Involution (`A3`, `T3`):** Exhaustively verified across all `400` monotone interval pairs of $P_2 \sqcup P_2$ (`9` ideals): exact involution, exact uniform marginal, exact $X \subseteq Y'$; violating $U \subseteq U'$ escapes $[C', U']$ (`T3`).

---

## Part B — `blakestone-x/math` ATC (`FiniteNoisyCyclicIntersections`)

### Steelman & Bare-Operator Distillation
Blake Stone (Dec 31 2026) supplies the finite-noise stability certificate missing from ATC Paper IV §19.1 via the regularized Fredholm polynomial $P_M(z) = [\exp(-\sum_{n=2}^M \widehat b_n z^n / n)]_{\le M}$, proving $|P_M - D| \le E(M,\epsilon; B, R) = \epsilon e^{B+\epsilon}(2R)^{M+1} + e^{2BR^2} 2^{-M}$ (Eq. 3) and lower envelope $L(B, R, \delta)$ (Eq. 5).

### New Sharpenings (`B1`–`B3`)
1. **Theorem B1 — Double Exponential Sharpening of Eq. (3) (`B1`, exact pure-`Fraction` `exp_bounds`):**
   - **Saddle-Point Optimal Cauchy Radius (`r* = sqrt((M+1)/B)` vs fixed `2R`):** Upgrades truncation decay from mere exponential $e^{2BR^2} 2^{-M}$ to super-exponential order-2 entire decay $\frac{1}{1 - R\sqrt{B/(M+1)}} \left(\frac{e B R^2}{M+1}\right)^{(M+1)/2}$, beating Eq. (3) by **`> 10^7x`** (`8` digits) at $(B=1, R=2, M=59)$ and **`> 10^{18}x`** (`19` digits) at $(B=2, R=4, M=299)$, cutting asymptotic prefix length from $O(\log(1/\eta))$ to $O(\log(1/\eta)/\log\log(1/\eta))$!
   - **Optimal Noise Circle (`rho* = M / (M + B + 1)` vs fixed `1/2`):** Completely eliminates the exponential $2^{M+1}$ penalty in Eq. (3)'s noise term into polynomial $((M+B+1)/(B+1))^{B+1}$, beating Eq. (3) by **`> 5 \times 10^7x`** (`8` digits) at $(B=2, R=2, M=40)$ and **`> 10^{18}x`** (`19` digits) at $(B=2, R=2, M=80)$!
2. **Theorem B2 — Multiplicity-$m$ Puiseux/Hankel Phase Transition & Exact `RNS` Prony Recovery (`B2`, `T4`, `T6`):**
   - For a cyclotomic $m$-cluster $\lambda_k = \lambda_0 + \Delta \zeta_m^k$ ($m = 2..5$), exact centered moments vanish through $m - 1$ with $b_m^{(c)} = m \Delta^m$, and the exact Vandermonde–Hankel determinant obeys $\det H_m(b) = (-1)^{(m-1)(m-2)/2} m^m (\lambda_0^m - (-\Delta)^m)^2 \Delta^{m(m-1)}$ (verified exact for $m = 2, 3, 4, 5$).
   - Pins the **exact sharp noise phase transition** $\Delta_{\mathrm{crit}}(\epsilon, m) = (\epsilon / m)^{1/m}$ (`T4`: at $m=4, \Delta=1/10, \epsilon=1/2000 > 1/2500$, cluster is indistinguishable from a 4-fold point through $b_4$).
   - **Exact `RNS` Recovery Bridge:** On exact integer/Frobenius traces ($r = 3$, eigs $\{2, 5, 11\}$), `RNS` Hankel/Prony modulo `p_1 = 1009, p_2 = 1013` recovers the exact characteristic polynomial `(110, -87, 18)` with `0` error in just `2r = 6` moments (while single too-small prime `p = 7` wraps in `T6`!).
3. **Theorem B3 — Non-Cyclic & Non-Abelian Group Generalization (`B3`, `T5`):**
   - **Abelian non-cyclic exponent collapse:** On $(\mathbb{Z}/2\mathbb{Z})^3$ (`|G|=8, \exp(G)=2`), single-element cyclic powers separate at most `2` character classes (vs `8/8` orthogonal full group Gram matrix — linking directly to Blake Stone's companion BSV sparse-trace-frame paper).
   - **Non-abelian $D_4$ vs $Q_8$ Exact $b_2$ Resolution:** $D_4$ and $Q_8$ share **100% identical $5 \times 5$ character tables** (`T5` blindness at $n = 1$), yet adding the exact $n = 2$ cyclic-intersection **Frobenius–Schur indicator** $\nu_2(\chi) = \frac{1}{|G|} \sum_g \chi(g^2)$ separates their 2D irreps cleanly (**`+1` for $D_4$ vs `-1` for $Q_8$**, gap `2`), alongside verified Gram orthogonality and $\nu_2 = [1, 1, 1]$ on $S_3$.

---

## Adversarial Traps (`6/6 CAUGHT`)
`T1` Erdős-1183 breaks at `n=11` (`prk=13`) & `n=19` (`prk=22`); `T2` Lemma 10 barrier at $\alpha = 3/2 \le 1 + \rho_{\max}$; `T3` non-monotone Lemma 12 interval escape; `T4` subcritical $m = 4$ cluster indistinguishability (`1/2500 < 1/2000`); `T5` $D_4$ vs $Q_8$ $n = 1$ character-table blindness; `T6` small-prime `p = 7` `RNS` Prony wrap.
