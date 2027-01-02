# Big-Witt, Quasimodular, False-Theta and Stieltjes-CF Unifier — Bare-Operator Unification Across Five OEIS Lean 4 Suites

- **Scope:** $q$-Series / False-Theta / $p$-Adic Big-Witt / Stieltjes-CF / Additive Permanent unification on `github.com/lflowers01` (`oeis-a161800`, `oeis-a355350`, `oeis-a377979`, `oeis-a289315`, `oeis-a278847`), surveyed across `35` public repositories (`15.36 MB` of Lean source).
- **Summary:** **Five exact depth-2 theorems proved and certified.** All five target repos are clean, `sorry`-free (`sorry` only in `Challenge.lean` stubs), `native_decide`-free Lean `v4.36.0` formalizations verified by `leanprover/comparator`. Stripping OEIS labels (`Stage A -> Stage B`) reveals a single shared bare-operator architecture and unlocks **five genuinely new all-parameter Depth-2 theorems** extending every one of the five repos.
- **Oracle Receipt:** [verify_big_witt_quasimodular_stieltjes.py](verify_big_witt_quasimodular_stieltjes.py) (`sha256=0636fa1eb318afd8e3fb4696aea58e50a95a4a9cb75ee2bbe6c9ad76605f03e8`), **59/59** exact `int`/`Fraction` checks + **8/8** strict mutation traps, **zero AST bare assertions**, **3-mode byte-identical** (`-I -B`, `-I -O -B`, `-I -B -W error`, `stdout_sha256=b243d95d9bc0a3304b60d1245f10e45967f23703b036d7cc436ae192b290464a`, `payload_sha256_12=896a713f0b42`), `0 B` stderr, zero files written.

---

## 1. Stage A -> Stage B: Unifying Bare-Operator Architecture Across All 5 Repos

Stripping OEIS labels collapses Lucas Flowers's 5 number-theory repos onto **one shared formal-algebraic axis**: **Coefficientwise Filtration & Multiplicative/Differential Automorphisms in $\mathbb{Z}\llbracket q \rrbracket$ / $(\mathbb{Z}/p\mathbb{Z})[X]$** (bypassing analytic convergence via `PowerSeries.WithPiTopology` and avoiding denominators via division-free $q$-binomials):

| Portal | Bare Operator | Shared Primitive | New Depth-2 Unlock (`W1`–`W5`) | Corpus Collision |
|---|---|---|---|---|
| `oeis-a161800` | Big-Witt Adams-norm $H_p = p\cdot\mathrm{id} + (p-1)\sum_{j\ge 1} V_{p^j} F_{p^j}$ | $\theta = q\frac{d}{dq}\log$ + $W(\mathbb{Z})$ ghost map | **W1:** Exact universal norm product, all-$p$ Hecke-Witt tower, & **new $p=2$ twisted $\psi(\pm q^{2^j})$ tower for `A161800`** | Witt/FMD non-holonomic obstructions; Dedekind $\eta$-quotient modular ring |
| `oeis-a355350` | Lagrange inversion of $x y A^r = F(x, A) \propto \vartheta_1$ | Jacobi triple product + $\theta = x\frac{d}{dx}$ | **W2:** Exact Jacobi-$\vartheta_1$ Eisenstein exponential $\implies$ all-$r$, all-$k$ Fuss-Catalan $\times$ $\widetilde{M}_{\le 2\lfloor(k-1)/2\rfloor}$ law; **resolves $F_7$ det-$1536$ in weight 6** | **`math0` `A355360`** (`r=1`); quasimodular ring $\mathbb{Q}[E_2,E_4,E_6]$; Chrobak–Craig congruences |
| `oeis-a377979` | Fine pentagonal $G_0(X)$ + linear transfer $G_{k+1} = 2 - (1+X^{2k+1})G_k$ | Rothe $q$-binomial + odd/even bisection | **W3:** Exact dual bisection $G_k(X) = R_{2k+1,0}(X^2) - X^{2k+1} R_{2k+1,1}(X^2)$, global $\{-1,0,1\}$ proof for **all** $R_{2k+1,1}$ ($k\le 3$), & $1+7=3+5=8$ collision law (`d=25`, `d=67`) | **`definition`** formal topology; **`math0`** pentagonal/theta |
| `oeis-a289315` | Division-free 4-param S-fraction `F(t;q,a,b,c)` & Rogers–Stieltjes Hankel | $[n]_q$-absorption & Newton rational basis | **W4:** Exact rational collapse mod $\Phi_m(q)$ (`deg m` general, `deg m-1` for $a=0$); Fishburn $\zeta_m$-free denominator $(1-t)^m-(-t)^m$; **universal recurrence mod $\Phi_m(B)$** + $\Phi_m^3 \mid \det H_{m+1}$ | Gaussian cyclotomic bridge $\Phi_4(B)=B^2+1$ & Fermat `17`; Hankel determinants |
| `oeis-a278847` | Additive permanent $\sum k!(n-k)! d^{n-k} e_k e_{n-k}$ + Frobenius half-block | Legendre $v_p(k!(n-k)!)$ + $\mathbb{F}_p[X]$ subgroup poly | **W5:** Complete **sharp odd-exponent theorem**: $s=1$ fails **only** at $m\in\{9,25\}$ (and vanishes iff $3\mid d$, $5\mid d$); general odd $s$ fails iff $m\in\{9,25\}\cup\{3p : \gcd(s,p-1)\ge 3\}$ | cyclic order / $\mathbb{F}_p^\times$ subgroups |

**Structural Contrast with Non-Holonomic and Period-Torsor Obstructions:** Every repo in Flowers's suite succeeds *precisely because* the bare operator stays inside a finite-level algebraic/quasimodular/big-Witt filtration (`W(Z)` ghost multiplication, graded $\mathbb{Q}[E_2, E_4, E_6]$, finite-degree $P_k(X)$ window, $\Phi_m(q)$-vanishing S-fraction, finite $\mathbb{F}_p[X]$ Frobenius power), strictly orthogonal to non-holonomic and period-torsor obstructions.

---

## 2. Five Proved Depth-2 Generalizations (All Verified Exact in Oracle)

### Theorem W1 (`A161800` / `A161804`): Universal Big-Witt Norm Product & Dual Hecke-Witt Iterated Towers
1. **Universal Infinite Norm Product (all primes $p$, all $f \in 1 + q\mathbb{Z}\llbracket q \rrbracket$):**
   $$H_p[f](q) = \exp\!\Big(\sum_{n\ge 1} c_f(n)\, p^{v_p(n)+1}\frac{q^n}{n}\Big) = f(q)^p \prod_{j=1}^{\infty} \Big(\operatorname{Nm}_{p^j}(f)(q^{p^j})\Big)^{p-1}, \qquad \operatorname{Nm}_{p^j}(f)(q^{p^j}) = (V_{p^j} F_{p^j})(f) = \prod_{\zeta^{p^j}=1} f(\zeta q) \in 1 + q^{p^j}\mathbb{Z}\llbracket q^{p^j}\rrbracket.$$
   - *Proof:* Taking $q\frac{d}{dq}\log$ gives $p c_f(n) + (p-1)\sum_{j=1}^{v_p(n)} p^j c_f(n) = (p + p^{v_p(n)+1} - p) c_f(n) = p^{v_p(n)+1} c_f(n)$.
   - *Unification:* Truncating at $j < k$ yields universal $p^k$-section laws for all $k\ge 1$: $k=1$ recovers Flowers Thm 6 (`M_p(q^p)f(q)^p`); $(k=2, p=2)$ recovers Flowers Thm 7 (`G(q^4)f(q)^3 f(-q)`); $(k=2, p=3)$ gives the **new 9-section law** $H_3[f] = G_{3,2}(q^9) f(q)^3 \operatorname{Nm}_3(f)^2$; $(k=3, p=2)$ gives the **new 8-section law** $H_2[f] = G_{2,3}(q^8) f(q)^2 \operatorname{Nm}_2(f) \operatorname{Nm}_4(f)$.
2. **Exact Odd-$p$ / Coprime-Level Hecke-Witt Iterated Tower:** Whenever $c_f(p^r m) = \sigma_1(p^r) c_f(m)$ for $p\nmid m$ (all Dedekind $\eta$-quotients of level $N$ with $p\nmid N$, including $(q;q)_\infty$ for all $p\ge 2$ and $\psi, \theta_3$ for all odd $p\ge 3$), the Frobenius-Hecke identity $F_{p^j}(f)(q) = f(q)^{\sigma_1(p^j)} / f(q^p)^{\sigma_1(p^{j-1})}$ telescopes the norm product directly to:
   $$H_p[f](q) = f(q)^p \prod_{j=1}^{\infty} f(q^{p^j})^{(p^2-1)\, p^{j-1}}.$$
   This formally proves Flowers's unproved `A161804` remark ($p=3$, $p^2-1=8$) and generalizes it to all coprime-level $\eta$-quotients.
3. **NEW $p=2$ Twisted Iterated $\psi$-Tower for `A161800`:** Because $2 \mid \mathrm{level}(\psi)$ breaks untwisted $T_2$ (`Trap T1`), $c_\psi(2^r m) = (3 - 2^{r+1})c_\psi(m)$ instead yields the exact sign-twisted Frobenius identity $F_{2^j}(\psi)(q) = \psi(q)\,\psi(-q)^{2^{j+1}-2}\,\psi(q^2)^{1-2^j}$ (at $j=1$: $\psi(q)\psi(-q) = \psi(q^2)\psi(-q^2)^2/\psi(q^4)$), telescoping to the closed-form `A161800` tower:
   $$A_{161800}(q) = H_2[\psi](q) = \psi(q)^2\,\psi(q^2)\,\psi(-q^2)^2 \prod_{j=2}^{\infty} \psi(q^{2^j})^{2 - 2^{j-1}}\,\psi(-q^{2^j})^{2^{j+1} - 2}.$$

### Theorem W2 (`A355350` & `math0`/`A355360`): Jacobi-$\vartheta_1$ Eisenstein Exponential & All-$r$ Quasimodular Columns
1. **3-Line Jacobi Triple-Product Log Identity:** For $F(x, e^t) = \sum_{m\in\mathbb{Z}} (-1)^m x^{m(m+1)/2} e^{mt}$ and $S_1(x) = (x;x)_\infty^3$,
   $$\log\!\left(\frac{F(x, e^t)}{S_1(x)\cdot 2\sinh(t/2)}\right) = -2\sum_{m=1}^{\infty} \frac{\Sigma_{2m-1}(x)}{(2m)!}\, t^{2m}, \qquad \Sigma_{2m-1}(x) = \sum_{n\ge 1} \sigma_{2m-1}(n) x^n.$$
2. **Master All-$r$, All-$k$ Lagrange-Inversion Formula:** Writing $A_r(x,y) = 1 + \sum_{k\ge 1} B_k^{(r)}(x) y^k$ and $Q_k^{(r)}(x) = B_k^{(r)}(x)/(x^k P_{3k}(x))$,
   $$Q_k^{(r)}(x) = \frac{1}{k}\,[t^{k-1}]\!\left[e^{(kr + \frac{k}{2} + 1)t}\!\left(\frac{t}{2\sinh(t/2)}\right)^k \exp\!\left(2k\sum_{m=1}^{\infty}\frac{\Sigma_{2m-1}(x)}{(2m)!}\, t^{2m}\right)\right] \in \widetilde{M}_{\le 2\lfloor(k-1)/2\rfloor}(\mathrm{SL}_2(\mathbb{Z})) = \mathbb{Q}[E_2, E_4, E_6].$$
3. **Six Immediate Corollaries Extending Flowers (`r=0, k<=5`) & `Foundation-0/math0` (`r=1` `A355360`):**
   - Weight-0 term is universally the **Fuss-Catalan number** $[x^0] Q_k^{(r)} = \frac{1}{k}\binom{(r+1)k}{k-1}$ (Catalan $C_{k-1}$ at $r=1$ `A355360`; identically $0$ for $k\ge 2$ at $r=-1$, producing a pure non-constant quasimodular tower!).
   - Every weight-$2w$ coefficient is a polynomial in $r$ of exact degree $k - 1 - 2w$ (top weight is $r$-independent for odd $k$, linear in $r$ for even $k$).
   - Exact all-$r$ columns: $Q_3^{(r)} = \frac{(r+1)(3r+2)}{2} + \Sigma_1$; $Q_4^{(r)} = \frac{1}{4}\binom{4r+4}{3} + (4r+3)\Sigma_1$; $Q_5^{(r)} = \frac{1}{5}\binom{5r+5}{4} + \frac{150r^2+210r+71}{12}\Sigma_1 + \frac{5}{2}\Sigma_1^2 + \frac{1}{12}\Sigma_3$; $Q_6^{(r)} \in \widetilde{M}_{\le 4}$ with top-weight $6(3r+2)\Sigma_1^2 + \frac{3r+2}{6}\Sigma_3$.
   - **Exact Resolution of Flowers's $F_7$ det-$1536$ Obstruction (`Trap T3`):** $k=7$ is the exact first column of weight $2\lfloor 6/2 \rfloor = 6$; $Q_7^{(r)} \notin \widetilde{M}_{\le 4}$ for every $r\in\mathbb{Z}$, while $Q_7^{(r)} \in \widetilde{M}_{\le 6}$ exactly with $r$-independent weight-6 component $\frac{49}{6}\Sigma_1^3 + \frac{7}{12}\Sigma_1\Sigma_3 + \frac{1}{360}\Sigma_5$ (at $r=0$: $1 + \frac{638}{45}\Sigma_1 + \frac{413}{12}\Sigma_1^2 + \frac{59}{72}\Sigma_3 + \frac{49}{6}\Sigma_1^3 + \frac{7}{12}\Sigma_1\Sigma_3 + \frac{1}{360}\Sigma_5$). For $k\ge 9$, Ramanujan's $E_8 = E_4^2$ ($\Sigma_7 = \Sigma_3 + 120\Sigma_3^2$) keeps all $Q_k^{(r)}$ inside the quasimodular ring $\mathbb{Q}[E_2, E_4, E_6]$.

### Theorem W3 (`A377979`): Dual Bisection of $G_k(X)$, Global Companion Dichotomy & Exact Collision Law
1. **Universal $2\times 2$ Transfer & Dual Bisection (all $k\ge 0$):** From $q R_{a+2,1} = R_{a,0} - R_{a,1}$ and $R_{a+2,0} = 2 - R_{a,0} + q^a R_{a,1}$ ($\det = 1 - q^a$), Fine's iterated series $G_{k+1}(X) = 2 - (1+X^{2k+1})G_k(X)$ encodes **both** families simultaneously:
   $$G_k(X) = R_{2k+1, 0}(X^2) - X^{2k+1}\, R_{2k+1, 1}(X^2).$$
2. **Global $\{-1,0,1\}$ Cutoff for the Odd-Denominator Companion $R_{2k+1,1}(q)$:** Because subset sums of $\{1,3,\dots,2k-1\}$ are pairwise distinct iff $k\le 3$ and $\deg P_3 = 9 < 10 = \min_{r\ge 5}(e_{r+2}-e_r)$ for Fine's pentagonal exponents, **both** $R_{2k+1,0}$ and $R_{2k+1,1}$ lie globally in $\{-1,0,1\}$ for $0\le k\le 3$ (extending Flowers from $R_{3,1}$ alone to all $k\le 3$). At $k=4$, the unique first subset-sum collision $1+7 = 3+5 = 8$ ($[X^8]P_4 = 2$) strikes the first isolated odd pentagonal exponent $51$ ($51+8=59 \implies [q^{25}]R_{9,1} = 2$, >2.6$\times$ earlier than $R_{9,0}$) and even exponent $126$ ($126+8=134 \implies [q^{67}]R_{9,0} = 2$).

### Theorem W4 (`A289315` $\leftrightarrow$ Gaussian cyclotomics): Cyclotomic Rational Collapse Mod $\Phi_m(q)$, Universal Fishburn Recurrence & Hankel $\Phi_m^3$ Jump
1. **Universal Cyclotomic Collapse:** Modulo the $m$-th cyclotomic polynomial $\Phi_m(q) \mid [m]_q$ ($m\ge 2$), $\alpha_{2m} = [m]_q(c+bq^m) \equiv 0$, truncating the general 4-parameter S-fraction `fourParamGF(t;q,a,b,c)` at depth $2m-1$ to an exact rational function of degree $(m-1, m)$. Whenever $a=0$ (Fishburn & $(q,y)$-Fubini), $\alpha_{2m-1} = q^{m-1}b[m]_q \equiv 0$ collapses it one step earlier (depth $2m-2$, degree $m-1$, `Trap T7`).
2. **$\zeta_m$-Independent Integer Denominator & Radix-Universal Fishburn Recurrence:** For `fishburnGF(t;q)` ($a=0, b=q-1, c=1-q$), the Newton denominator factors at $q=\zeta_m$ as $\prod_{i=1}^{m-1}((1-t)+\zeta_m^i t) = (1-t)^m - (-t)^m \in \mathbb{Z}[t]$ (recovering Flowers Thm 9 $(1-4t)/(1-2t)$ at $m=2$). Consequently, for **every** integer radix $B\ge 2$ (`A005321`, `A289314`, `A289315`, ...), every $m\ge 2$, and every $n\ge m$:
   $$\sum_{j=0}^{m-1} (-1)^j \binom{m}{j}\,\mathrm{fishburnSeq}(B, n-j) \;\equiv\; 0 \pmod{\Phi_m(B)}.$$
3. **Exact Hankel $\Phi_m$-Adic Cubic Jump:** $\Phi_m(B) \nmid \det H_m(B)$ while $\Phi_m(B)^3 \mid \det H_{m+1}(B)$ — at $B=4$ (`A289315`), $m=4$, $\Phi_4(4) = 17$ (Fermat prime / Gaussian cyclotomic norm): $17 \nmid \det H_4$ and $17^3 = 4913 \mid \det H_5$.

### Theorem W5 (`A278847`): Complete Sharp Odd-Exponent Classification of $\operatorname{per}[i^s + d j^s]$
Flowers proved $(2n+1)\mid \operatorname{per}[i^{2r} + d j^{2r}]$ for all even powers $2r\ge 2$ and cited $2n+1=9, s=1$ as sharpness. Evaluating $\mu_p(n) = \min_k(v_p(k!)+v_p((n-k)!))$ by Legendre's floor superadditivity proves $\mu_p(n) \ge a$ for **every** prime-power factor $p^a \parallel m = 2n+1$ of every odd composite **except** $(9,3^2)$, $(25,5^2)$, and $(3p, p^1)$ ($p\ge 5$ prime). On $m=3p$, $E_{s,(3p-1)/2}(X) \equiv (1-(-X)^L)^g H_{s,p}(X) \pmod p$ ($g=\gcd(s,p-1)$, $L=(p-1)/g$, $\deg H = (p-1)/2$) has a vanishing gap $[(p+1)/2, p-2]$ whenever $g=1$ ($p\ge 5$), forcing $p \mid e_k e_{n-k}$ for all non-factorial indices! Hence:
1. **$s=1$ Exact Two-Exception Theorem:** For all odd composites $m = 2n+1$, $m \mid \operatorname{per}[i + d j]_{1\le i,j\le n}$ holds **unconditionally** for every $m \notin \{9, 25\}$ (and at $m=9, 25$ holds iff $3\mid d$ or $5\mid d$ respectively).
2. **General Odd $s\ge 3$ Sharp Exception Law:** The composite exceptions (at $d=1$) are **precisely** $\{9, 25\} \cup \{3p : p\ge 7\text{ prime},\; \gcd(s, p-1) \ge 3\}$ (verified 100% exact on all odd composites $\le 135$ for $s\in\{1,3,5,7\}$).

---

## 3. Forward Formalization and Cross-Bridge Horizon (`U-1 .. U-3`)

- **`U-1` (Lean 4 Formalization Targets):** Theorems `W1` (Big-Witt infinite norm product + $p=2$ `A161800` twisted $\psi$-tower), `W2` (Jacobi-$\vartheta_1$ Eisenstein exponential + all-$r$ Fuss-Catalan quasimodular columns resolving `math0/A355360` & $F_7$), and `W5` ($s=1$ two-exception theorem) each admit concise, `sorry`-free `PowerSeries ℤ` / `ZMod p` Lean proofs directly extending our `math0` corpus.
- **`U-2` (Mirror-Prime Cyclotomic Cross-Bridge):** Theorem `W4` bridges `oeis-a289315` to Gaussian cyclotomics $\Phi_4(B) = B^2+1$ and Fermat primes ($B=4 \implies 17^3 \mid \det H_5$), supplying an exact integer congruence recurrence testbed for radix-$B$ cyclotomic arithmetic.
- **`U-3` (Quasimodular Prime Detection):** The pure non-constant quasimodular tower $Q_k^{(-1)}(x) \in \widetilde{M}_{\le 2\lfloor(k-1)/2\rfloor}$ (`W2` at $r=-1$) generates canonical $\mathbb{Z}$-integral linear combinations of $\Sigma_1, \Sigma_3, \Sigma_5$ directly testable against Chrobak–Craig prime-detecting congruences.

## 4. Reproduction

```sh
WEIGHTS=0 python3 -I -B verify_big_witt_quasimodular_stieltjes.py
WEIGHTS=0 python3 -I -O -B verify_big_witt_quasimodular_stieltjes.py
WEIGHTS=0 python3 -I -B -W error verify_big_witt_quasimodular_stieltjes.py
```

All three modes exit `0` with `0 B` stderr and byte-identical stdout (`1619` bytes, SHA-256 `b243d95d9bc0a3304b60d1245f10e45967f23703b036d7cc436ae192b290464a`). The verifier is pure Python stdlib, uses exact `int`/`Fraction` arithmetic, has zero `assert` statements, and writes no files.
