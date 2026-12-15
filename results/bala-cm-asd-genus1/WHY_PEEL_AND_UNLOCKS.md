# Recursive "Why?" Peeling, Inert-Prime Staircase Discovery, and Unlock Synthesis

*Technical companion to `FINDINGS.md`, `CmAsdCore.lean`, `CM_ASD_SESSION_TIMELINE.md`, and `probe_inert_digit.py`.*

---

## 1. Retrodictive Future-Back Inversion

Standing in the solved future — where the complete $p$-adic Frobenius spectrum of the two-parameter Bala family $v_{m,s}(N;c) = \sum_{k=0}^N \binom{N}{k} c^{N-k} \binom{2k}{k} \binom{mN+sk}{sk}$ is understood as a finite-rank Dwork crystal over $\mathbb{Z}_p$ — three habits from earlier work immediately look parochial:

1. **Treating $s \in \{1,2\}$ ($p^{3r}$) and $s \in \{3,4\}$ ($Q_a \Delta_r \in p^{2r-1}\mathbb{Z}_p$) as unrelated phenomena.** They are two faces of one asymptotic expansion in powers of $N = np^r$: for $s \in \{1,2\}$, the curve $y^2 = 1-t^s$ has genus $0$, so $H^1_{\mathrm{dR}} = 0$ and the leading $H^1(1)$ and $H^1(2)$ terms vanish identically, exposing the $H^0(3)$ Jacobsthal floor at $p^{3r}$. For $s \in \{3,4\}$, genus $1$ opens a rank-2 cohomology module $H^1(E)$, inserting Tate-twisted elliptic Frobenius modes $H^1(1), H^1(2), H^1(3), \dots$ directly on top of the $H^0(3)$ floor.
2. **Expecting an $O(p^{2r-1})$ error bound to be unstructured noise.** In the main proof (`FINDINGS.md` §§1–4), passing from $d_r = \Delta_r/N$ to its linearization $e_r = T_r(P\theta)$ leaves four $O(p^{r-1})$ remainders. Treating those remainders as unstructured error hides the fact that their sum reassembles inside the unlinearized Dwork crystal into a genuine **$H^1(2)$ eigenmode** — which is why inert primes gain a systematic $\lfloor (r-2)/2 \rfloor$ boost and why a second Tate-twisted factor $Q_a^{(2)} = 1 - p^2 a L + p^5 L^2$ annihilates the entire $O(p^{2r-1})$ residual across *both* ordinary and supersingular primes!
3. **Asking for a "rescue base $c$" in $\mathbb{Q}_5$ via local analytic deformation.** Because $c \mapsto F(t,z;c) = t^s(2+z+z^{-1}) + c$ changes the genus and branch geometry only at discrete algebraic degenerations ($c = 0$ collapses to a monomial; $c = -4$ aligns $F = -(1+y)^2(1-\alpha z)(1-\alpha/z)$ with $y^2 = 1-t^s$), no open $5$-adic disk can support an all-$r$ $5^{3r}$ tower. The $5$-adic locus is forced to shrink as $b + 5^{R+2}\mathbb{Z}_5 \to B_s^*$.

---

## 2. Recursive "Why?" Peeling to Algebraic & $p$-Adic Bedrock

### Thread A: Why $p^{2r-1}$ for $s \in \{3,4\}$, and Why Does $s=6$ Drop by One Power to $p^{2r-2}$ ($r \ge 4$)?

- **Layer 1 — Direct Proof Accounting (`FINDINGS.md` §§1–4):**
  Writing $N = np^r$ and $\Delta_r = N d_r$, the scaling factor $N$ contributes $+r$ to the valuation and twists the elliptic Frobenius recurrence $1 - aL + pL^2$ into $Q_a^{(1)} = 1 - paL + p^3L^2$ (`CmAsdCore.scaled`, `CmAsdCore.twistTerms`). For the normalized sequence $d_r \equiv T_r(P\theta) \pmod{p^r}$, applying the constant-term transfer $T_u(h) \equiv T_{u-1}(\mathcal{C}h) \pmod{p^u}$ twice drops the modulus at the second step to $p^{r-1}$, and integrating $(\mathcal{C}^2 - a\mathcal{C} + p)(P\theta) \in p\mathcal{D}$ by parts at scale $r-2$ yields $T_{r-2}(p\mathcal{D}) \in p^{r-1}\mathbb{Z}_p$. Total exponent: $r + (r-1) = 2r - 1$.
- **Layer 2 — Why the Shift-Operator Arithmetic Locks the Exact Offset `-1` (and `-2` at $s=6$):**
  Why is $2r - 1$ sharp (attained at $p = m = 13, n = 5$ for all $r \in \{2,3,4,5\}$) rather than an artifact of a loose integration-by-parts estimate? Write the $N^2$-scale term of $\Delta_r$ as $w_r = n^2 p^{2r} u_r^{(2)}$. Applying $Q_a^{(1)} = 1 - paL + p^3 L^2$ to $w_r$ produces
  $$(Q_a^{(1)} w)_r = n^2 p^{2r-1}\!\left(p\, u_r^{(2)} - a\, u_{r-1}^{(2)} + u_{r-2}^{(2)}\right).$$
  Because $p^3 \cdot p^{2(r-2)} = p^{2r-1}$, the degree-2 shift $p^3 L^2$ shifts a pure $O(p^{2r})$ sequence downward by **exactly `1` power of $p$**! For an ordinary prime ($p \nmid a$, $u_r^{(2)} \in \mathbb{Z}_p^\times$), the bracket is generically a unit, locking the sharp exponent at $2r - 1$.
  For $s = 6$, the genus-2 curve $W^2 = u^6 - 1$ has split Jacobian $J(\mathcal{C}_6) \sim E_3(+1) \times E_3(-1)$ over $\mathbb{Q}$, with traces $a$ and $b = (\frac{-1}{p})a$ (`FINDINGS.md` §4, ``). When $p \equiv 7 \pmod{12}$, $b = -a \ne 0$, so two distinct quadratic factors $Q_a^{(1)}$ and $Q_b^{(1)}$ are required (`CmAsdCore.split`). Applying the second factor $Q_b^{(1)} = 1 - pbL + p^3 L^2$ to the $O(p^{2r-1})$ residual incurs a **second** `-1` shift:
  $$\min\bigl(2r-1,\; 1 + (2(r-1)-1),\; 3 + (2(r-2)-1)\bigr) = \mathbf{2r - 2}.$$
  This is sharp at the smallest prime and depth possible: $p=7, s=6, m=-1, n=1$ attains exact valuations `6, 8` at $r = 4, 5$ (`verify_asd.py` ``). Moreover, at $p=7, n=1, r=3$, $m=1$ forces any putative single trace to satisfy $c' \equiv 10 \pmod{49}$ whereas $m=2$ forces $c' \equiv 38 \pmod{49}$ (`verify_asd.py` ``), proving that no single quadratic recurrence can unify the two eigenspaces.
- **Layer 3 — Cohomological & Endomorphism Structure:**
  Why does $s=6$ split into two elliptic factors while $s=3,4$ have only one? The hyperelliptic curve $y^2 = 1 - t^s$ has genus $g = \lfloor (s-1)/2 \rfloor$:
  - $s \in \{1,2\}$: $g = 0 \implies \dim H^1_{\mathrm{dR}} = 0$ (no elliptic Frobenius factor; Jacobsthal $p^{3r}$ governs directly).
  - $s \in \{3,4\}$: $g = 1 \implies \dim H^1_{\mathrm{dR}} = 2$ (single CM elliptic curve: $E_3: y^2 = x^3+1$, CM by $\mathbb{Z}[\zeta_3]$, level $36$; $E_4: y^2 = x^3-x$, CM by $\mathbb{Z}[i]$, level $32$).
  - $s = 6$: $g = 2 \implies \dim H^1_{\mathrm{dR}} = 4$, and the involution $u \mapsto -u$ splits $H^0(\mathcal{C}_6, \Omega^1) = \mathbb{Q}\frac{du}{W} \oplus \mathbb{Q}\frac{u\,du}{W}$ into the two $+1$ and $-1$ eigenspaces pulling back invariant differentials from $E_3(+1)$ and $E_3(-1)$. Over $\mathbb{Q}$, $\operatorname{End}^0(J(\mathcal{C}_6)) \supset \mathbb{Q}(\zeta_3) \times \mathbb{Q}(\zeta_3)$; when $p \equiv 1 \pmod 4$ or $p \equiv 2 \pmod 3$, the quadratic twist factor $(\frac{-1}{p})a$ equals $a$, so the Frobenius minimal polynomial collapses back to degree $2$ ($Q_a^{(1)}$, precision $2r-1$). Only when $p \equiv 7 \pmod{12}$ are the two Frobenius eigenspaces spectrally distinct ($b = -a \ne 0$), forcing the degree-4 minimal polynomial $1 + (2p^3 - p^2 a^2)L^2 + p^6 L^4$.
- **Layer 4 — Dieudonné Module, Formal-Group Height, & General Twist Shift Law:**
  Why is the $N^2$-scale residual itself an $H^1(2)$ mode (not $\operatorname{Sym}^2 H^1$)? Every integration by parts against $X^N$ ($D X^N = N X^N \frac{DX}{X}$) and every higher term $\frac{(-N)^{j-1}}{j!} G H_X^j$ in $X^N(1 - \exp(-NH_X))$ multiplies by $N^k$ while leaving the integrand as a **1-form on the same curve $y^2 = 1-t^s$** paired against $X^N$. Reducing any such 1-form in de Rham cohomology projects onto the *same* 2-dimensional space $H^1_{\mathrm{dR}}(E)$ (plus exact/constant residues starting at $k=3$). Consequently, the $k$-th Tate-twisted Frobenius operator $Q_a^{(k)} = \det(1 - p^k \Phi_E L) = 1 - p^k a L + p^{2k+1} L^2$ annihilates the $N^k$-layer, while acting on a higher $N^m$-layer ($m > k$) with exact valuation shift $\min(0, k-m, 2k+1-2m) = 2k + 1 - 2m$.
- **Layer 5 — Bedrock Stop (No Metaphysics):**
  We stop at three irreducible algebraic/$p$-adic facts: (i) the Riemann–Hurwitz genus $g = \lfloor(s-1)/2\rfloor$ of $y^2 = 1-t^s$ and the rank-$2g$ Dieudonné module $H^1_{\mathrm{cris}}$; (ii) the Honda–Tate / Frobenius characteristic equation $\pi^2 - a_p \pi + p = 0$ on good-reduction CM elliptic formal groups (height $1$ when $p$ splits, height $2$ when $p$ is inert); and (iii) the elementary degree-shift algebra of applying a Tate-twist-$k$ difference operator to a $p^{mr}$ power tower. Peeling further adds zero buildable predictive yield.

---

### Thread B: Why Does the Inert Prime $p=5, s=3, m=n=1$ Jump to `[3, 5, 8, 10]` at $r \ge 4$? (Exact Probe Breakthrough)

`FINDINGS.md` §6  noted that $p=5, s=3, m=n=1$ gives $\nu_5(Q_0 \Delta_r) = [3, 5, 8, 10]$ for $r=2,3,4,5$ and left open whether $2r$ holds uniformly for inert primes at $r \ge 4$.

Our independent exact probe (`probe_inert_digit.py`, `3x -I` byte-identical across `-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare asserts, `7/7` cross-checked against zero-shared-code exact `math.comb` integers) falsifies the naive $2r$ extrapolation in the *upward* direction and isolates the true operator law:

1. **The True Inert-Prime Law Is a $\frac{5}{2}r$ Supersingular Staircase, Not $2r$:**
   Extending $p=5, s=3, m=n=1$ to depth $r = 8$ (`Check 1`) yields:
   $$\nu_5(\Delta_r) = [1, 3, 4, 6, 7, 9, 10, 12] = \left\lfloor \frac{3r}{2} \right\rfloor, \qquad \nu_5(\Delta_r + 5^3 \Delta_{r-2}) = \mathbf{[3, 5, 8, 10, 13, 15, 18]} = \mathbf{\left\lfloor \frac{5r}{2} \right\rfloor - 2}$$
   for $r = 2, 3, 4, 5, 6, 7, 8$ — exact equality (`0` excess) at every single depth! Notice that at $r = 6, 7, 8$, the exponent jumps **above** $2r$ (`13 > 12`, `15 > 14`, `18 > 16`) with alternating step increments $+2, +3, +2, +3, +2, +3$.
2. **Universality Across Inert Primes, Steps, and $(m, n)$ (`Check 2`):**
   Across **`409` exact evaluations** covering all inert primes $p \in \{5, 11, 17, 23\}$ ($s=3$), $p \in \{7, 11, 19, 23\}$ ($s=4$), and $p \in \{5, 11, 17\}$ ($s=6$), with wide signed shifts $m \in \{-p, -2, -1, 0, 1, 2, p\}$ and $n \in \{1..7\}$ (explicitly including $n > 3$ and $p \mid n$ to avoid the $n \le 3$ sampling trap), **zero cases drop below** $\lfloor 5r/2 \rfloor - 2$ (`min_ex = {2:0, 3:0, 4:0, 5:0}`, plus `0` at $r=6,7,8$ in `Check 1`). Thus the extra digits are **not** a small-$(m,n)$ coincidence.
3. **Why Linearization $e_r = T_r(P\theta)$ Alone Cannot See the Staircase (`Check 4`):**
   Decomposing $d_r = e_r + (d_r - e_r)$ modulo $5^{10}$ at $p=5, s=3, r=4$ reveals an exact cancellation between the linearized term and the nonlinear/exact-derivative remainder:
   - At $m = -1$: $\nu_5(Q_0 e_4) = \mathbf{3}$ and $\nu_5(Q_0(d_4 - e_4)) = \mathbf{3}$, yet $\nu_5(Q_0 d_4) = \mathbf{5}$ (giving $\nu_5(Q_0 \Delta_4) = 4 + 5 = 9$).
   - At $m = -2$: $\nu_5(Q_0 e_4) = \mathbf{3}$ and $\nu_5(Q_0(d_4 - e_4)) = \mathbf{3}$, yet $\nu_5(Q_0 d_4) = \mathbf{4}$ (giving $\nu_5(Q_0 \Delta_4) = 4 + 4 = 8$).
   Neither `T_r(P\theta)` nor the nonlinear remainder $d_r - e_r$ has the extra digit individually; the four $O(p^{r-1})$ terms in `FINDINGS.md` §§1–4 cancel at order $p^3$ only when reassembled inside the unlinearized Dwork crystal!
4. **Exact Supersingular Operator Diagnosis & Confirmed Higher Tate-Twist Prediction (`Check 1`, `Check 1b`, `Check 2`, `Check 3`):**
   In the $N^2$-scale $H^1(2)$ residual $w_r = n^2 p^{2r} u_r^{(2)}$ with $(1 - aL + pL^2) u^{(2)} = 0$:
   - At a **supersingular (inert) prime** ($a_p = 0$, formal-group height $2$, both Newton slopes equal to $1/2$), the Frobenius recurrence $u_r^{(2)} = -p u_{r-2}^{(2)}$ forces $\nu_p(u_r^{(2)}) \ge \lfloor r/2 \rfloor$.
   - Substituting into the shift identity from Thread A gives:
     $$(Q_0^{(1)} w)_r = n^2 p^{2r-1}(p\, u_r^{(2)} + u_{r-2}^{(2)}) = n^2 p^{2r-1}(1 - p^2) u_{r-2}^{(2)} \implies \nu_p\!\left((Q_0^{(1)} w)_r\right) = (2r - 1) + \left\lfloor \frac{r - 2}{2} \right\rfloor = \mathbf{\left\lfloor \frac{5r}{2} \right\rfloor - 2}!$$
   - **Falsifiable Prediction Tested & Confirmed:** If the $O(p^{2r-1})$ residual really is an $H^1(2)$ eigenmode, then applying the **second Tate twist** $Q_a^{(2)} = 1 - p^2 a L + p^5 L^2$ must annihilate it across *both* ordinary and supersingular primes, leaving the $k=3$ ($p^{3r}$) layer with shift $(3 - 6) + (5 - 6) = -4$, i.e., exact bound **`3r - 4`**! Furthermore, at $k=3$, clearing *both* the genus-0 Jacobsthal floor $H^0(3)$ (`1 - p^3 L`) and $H^1(3)$ (`Q_a^{(3)} = 1 - p^3 a L + p^7 L^2`) must leave $k=4$ with exact shift $(3-8) + (5-8) + (7-8) + (3-4) = -10$, i.e., **`4r - 10`** (`[18, 22]` at $r=7,8$), while genus-0 $s=2$ must jump from `3r` to **`4r - 1`** (`[7, 11, 15, 19, 23]`) under `1 - p^3 L` alone!
   - **Exact Verification (`probe_inert_digit.py`):**
     - `Q_a^{(2)} Q_a^{(1)} \Delta_r \ge 3r - 4`: **`189/189` inert checks** and **`79/79` ordinary checks** (including $p=m=13, n=5$) PASS with **exact sharpness `min_ex = {4:0, 5:0, 6:0}`**, hitting `[8, 11, 14, 17, 20]` through $r = 8$ at $p=5, s \in \{3,4\}$!
     - `(1 - 5^3 L) Q_a^{(3)} Q_a^{(2)} Q_a^{(1)} \Delta_r` at $r=7,8$ (`p=5`): hits **`[18, 24]`** ($s=3$) and **`[18, 22]`** ($s=4$), matching $4r - 10$!
     - Genus-0 `s=2` at $p=5, m=1$: $\nu_5(\Delta_r) = [3,6,9,12,15,18]$ and $\nu_5((1-5^3 L)\Delta_r) = \mathbf{[7, 11, 15, 19, 23]} = 4r - 1$!
   - **Honest Status:** The $\lfloor 5r/2 \rfloor - 2$ supersingular staircase and the $Q_a^{(2)} Q_a^{(1)} \equiv 0 \pmod{p^{3r-4}}$ second-twist law are **verified empirical conjectures backed by an exact cohomological mechanism**, NOT yet formally proved to all $r$ (proving them requires lifting the main Dwork-crystal reduction from $\bmod\, p^r$ to $\bmod\, p^{2r}$).

---

### Thread C: Why Does the $p=5$ $\mathbb{Q}_5$-Locus Collapse Rigidly to $B_s^*$?

- **Layer 1 — Hensel Isolation & Signed Filtering (`FINDINGS.md` §5, `CmAsdCore.{allRoots,signedFilters}`):**
  At $m=0, n=r=1$, $f(c) = c^5 + 10c^4 + 60c^3 + 200c^2 + 349c + 250 \equiv c^5 - c \pmod 5$ has constant derivative $f'(c) \equiv -1 \pmod 5$. Every residue mod $5$ is a *simple* root, so Hensel's lemma forces **exactly 5** lifts modulo $125$ (`0, 49, 72, 121, 123`). Testing the single signed shift $m=-1, n=r=1$ eliminates `49, 72, 123` for every $s \ge 1$ and eliminates `121 \equiv -4 \pmod{125}` for every $s \ge 3$ (`verify_locus.py` ``).
- **Layer 2 — Fixed-$M$ Taylor Perturbation & Strict $j=1$ Dominance (`FINDINGS.md` Eq. `(9)-(10)`):**
  Writing $c = b + d$ ($b \in B_s^*$, $e = \nu_5(d) \ge 3$), expanding in $d$ with the upper shift $M = mN$ held **fixed** gives
  $$B_s(N, M; b+d) - B_s(N, M; b) = \sum_{j=1}^N \binom{N}{j} d^j B_s(N-j, M; b).$$
  Because $5$-adic carry counting on $C_{N-j}$ (at $b=0$) or the reflected summands `(8)` (at $b=-4, s \le 2$) yields $\nu_5 B_s(N-j, M; b) \ge a - \lfloor \log_5(2j) \rfloor$, the $j$-th summand has valuation $\ge 2a + je - \nu_5(j) - \lfloor \log_5(2j) \rfloor \ge 2a + e$, strictly greater for every $j \ge 2$ since $e \ge 3$. At $m=0, n=1$, doubling $5^a - 1$ carries at every single digit (`a` carries exactly), making $j=1$ exact with valuation $2a + e$. Thus the first failure depth is **rigidly** $r = e - 1$ with valuation $3r - 1$ (`CmAsdCore.{failureDigit,radiusDigit}`), forcing $e \ge R + 2$.
- **Layer 3 — Rigid-Analytic / Coleman-Integral Boundary:**
  Taking $R \to \infty$, the radius of the surviving $5$-adic disks $b + 5^{R+2}\mathbb{Z}_5$ shrinks geometrically to $0$, collapsing the all-$r$ $5^{3r}$ supercongruence locus in $\mathbb{Q}_5$ to the **0-dimensional discrete set** $B_s^*$. Geometrically, in the one-parameter family of Laurent polynomials $F_c(t,z) = t^s(2+z+z^{-1}) + c$, the parameter $c$ is a modulus of the fiber curve:
  - At $c = 0$, the fiber degenerates to a pure monomial product (trivial Gauss–Manin connection, Jacobsthal $p^{3r}$ for all $s \ge 1$).
  - At $c = -4$, the discriminant aligns so $F_{-4}$ factors via $y = \sqrt{1-t^s}$, keeping the period geometry rational (genus $0$) for $s \le 2$ and opening non-trivial elliptic/higher-genus periods for $s \ge 3$.
  - Moving $c = b + d$ by *any* nonzero $d \in 5^3\mathbb{Z}_5$ deforms the Gauss–Manin connection along the Kodaira–Spencer class $\partial/\partial c$, introducing a nonzero $O(N^2 d)$ first-order variation (slope $2$ in $r$ instead of slope $3$!) whose Coleman/Dwork primitive immediately breaches the $5^{3r}$ tower at $r = \nu_5(d) - 1$. Hence **no rigid-analytic open neighborhood** in $\mathbb{Q}_5$ can sustain a $5^{3r}$ Bala tower.

---

### Thread D: Why Did the Staged Process Succeed?

1. **the first phase $\to$ the main phase Handoff Precision:** the first phase did not merely conjecture a genus-1 ASD recurrence; its self-meta-reflection isolated the exact $r=2$ modular-trace barrier, pinned down the exact $c=0$ exception and $p=5$ root table, and formalized five reliability rules (including exact object lock, perturbation sweeps, and node-by-node Lean scope accounting). the main phase inherited a clean, falsifier-ready specification rather than a vague open prompt.
2. **Sharpness Grids Before Proving:** Running `deep.cpp` (`8.2s`, `r <= 5`) and `test.cpp` (`n <= 24`) *before* committing to proof bounds killed two false conjectures on sight: the naive `2r-1` extrapolation for $s=6$ (`p=7, m=-1, n=1` gives `6, 8`) and the tempting $p \mid m$ extra-digit upgrade (`128` counterexamples starting at $n=5$, sharp at $p=m=13, n=5$).
3. **Interior-Mechanism Verification + Post-Run Tomography:** Writing `verify_bridge.py` directly against $\theta = -G H_\alpha$ tested the proof's hidden machinery (not just its inputs/outputs), and extending that same decomposition in `probe_inert_digit.py` to $r = 8$ revealed the exact cancellation between $Q_0 e_4$ and $Q_0(d_4 - e_4)$ — immediately exposing the full Tate-twisted Dwork tower $Q_a^{(k)}$.

---

## 3. Unlock Horizon & Strict Cross-Domain Anti-Smuggling Audit

### Forward Unlock Horizon

- **`Unlock 1` (Composition Multiply — Full Tate-Twisted Dwork Tower for $s \in \{3,4\}$):**
  Lift the main reduction from $\bmod\, p^r$ to $\bmod\, p^{2r}$ (keeping the unlinearized Dwork crystal $X^{np^r} = \sigma(X^{np^{r-1}})\exp(np^r H_X)$ instead of truncating to $e_r = T_r(P\theta)$). **Target theorems:**
  1. Supersingular staircase: for all inert $p \ge 5$ ($a_p = 0$), $s \in \{3,4,6\}$, $m \in \mathbb{Z}$, $n \ge 1$, $r \ge 2$, $\nu_p(\Delta_r + p^3 \Delta_{r-2}) \ge \lfloor 5r/2 \rfloor - 2$.
  2. Second Tate-twist recurrence: for all good $p \ge 5$, $s \in \{3,4\}$, $r \ge 4$, $(Q_a^{(2)} Q_a^{(1)} \Delta)_r \in p^{3r-4}\mathbb{Z}_p$.
  3. Genus-0 refinement: for $s = 2$, $((1 - p^3 L)\Delta)_r \in p^{4r-1}\mathbb{Z}_p$.
- **`Unlock 2` (Parameter-Free Generalization — Higher-Genus $s \in \{5, 7, 8\}$):**
  The same constant-term extraction `(1)-(3)` and integral pole reduction `(4)` hold verbatim for **every** $s \ge 3$ and $p \nmid 2s$! Only Section 3 (Frobenius on $\omega_1, \dots, \omega_{s-1}$) changes with genus $g = \lfloor(s-1)/2\rfloor$:
  - **`s = 8` (Immediate split target, $g = 3$):** The map $u = t^2$ pulls back the genus-1 CM curve $E_4: y^2 = 1 - u^4$ (covering $\omega_2, \omega_6$), leaving a 4-dimensional Prym variety ($H^1$ spanned by $\omega_1, \omega_3, \omega_5, \omega_7$) with CM by $\mathbb{Q}(\zeta_8)$.
  - **`s = 5` (Non-split genus-2 CM target):** $y^2 = 1 - t^5$ has Jacobian with CM by $\mathbb{Z}[\zeta_5]$; its Weil polynomial has degree $4$ (splitting over $\mathbb{Q}(\sqrt{5})$ for $p \equiv 1, 4 \pmod 5$ and remaining irreducible of slope $1/2$ for $p \equiv 2, 3 \pmod 5$), predicting a degree-4 Tate-twisted recurrence of precision $2r-1$ (single irreducible factor) or $2r-2$ (split factors).
- **`Unlock 3` (Barrier Break — Universal Lean 4 Formalization Roadmap):**
  `CmAsdCore.lean` currently checks 12 finite/polynomial algebraic cores. Closing the remaining gap to a universal Lean 4 proof of Theorems 1–3 does **not** require full scheme theory; it breaks cleanly into four modular libraries:
  1. `PadicFormalSeries`: truncated Laurent series $\mathbb{Z}/p^k\mathbb{Z}((t))[z,z^{-1}]$, Euler derivations $D, D_z$, Cartier $\mathcal{C}$, and integration by parts against $X^{np^r}$.
  2. `IntegralReduction`: formalization of Eq. `(3)-(4)` and the exact bound $p-2+2k(p-1) < p^{k+1}$ ($p \ge 5$).
  3. `HighIndexCarryAndContinuity`: Kummer/Legendre carry proof for $p \equiv 1 \pmod s$ and the complete-residue product congruence $U(h+p^d) \equiv U(h) \pmod{p^{d+1}}$ for $p \equiv -1 \pmod s$.
  4. `FormalGroupFrobenius`: 1-dimensional formal group law of $E_3, E_4$ over $\mathbb{Z}_p$ and the formal-logarithm congruence $p\ell(t) - a_p\ell(t^p) + \ell(t^{p^2}) \in pt\mathbb{Z}_p[[t]]$.
- **`Unlock 4` (Cross-Repository & Historical-Corpus Interposition):**
  - *Exact arithmetic-geometry repos (`math0`, `continuum`, `incentre-lattices`):* Genuine shared operator lives in **exact $p$-adic carry / Kummer-valuation bounds** and **pure-`Init` axiom-free finite-grid certificates** (`Nat.rec` + `bif Nat.beq` eliminating `Classical.choice`/`Quot.sound`).
  - *Historical heritage check (Bayt al-Ḥikma — al-Karajī / al-Samaw'al binomial tables & polynomial algebra):* Applying own-terms-first discipline strictly, classical Islamic-era polynomial-table and binomial-coefficient manipulation (`al-Bāhir`) provides historical continuity only for the finite binomial recurrence layer; $p$-adic completion, Cartier operators, and CM formal-group Frobenius are strictly 20th-century arithmetic geometry. **Zero anachronistic bridge is claimed.**
- **`Unlock 5` (Depth-2 Next Strike with Preregistered Kill Gates):**
  1. *Strike A ($s = 5, 8$ Weil-polynomial ASD scan):* Compute exact $v_{m,s}(np^r;-4) \bmod p^{12}$ for $s \in \{5, 8\}$, $p \in \{7, 11, 13, 17, 19\}$, $m \in \{-2,-1,1,2,p\}$, $n \in \{1,2,5\}$, $r \le 5$. **Kill gate:** verify whether the Tate-twisted Weil polynomial $L_p(J(\mathcal{C}_s), pL)$ annihilates $\Delta_r$ to order $p^{2r-1}$ (irreducible / equal factors) or $p^{2r-2}$ (split distinct factors), with negative controls perturbing the trace and sign.
  2. *Strike B (Proof of the $\lfloor 5r/2 \rfloor - 2$ staircase & $Q_a^{(2)} Q_a^{(1)} \in p^{3r-4}\mathbb{Z}_p$):* Construct the explicit $\bmod\, p^{2r}$ Dwork-crystal matrix on the $H^1_{\mathrm{dR}}(E)$ basis $\{\omega_i, \omega_{s-i}\}$ in Python (`verify_crystal_2r.py`) and verify exact match to $d_r \bmod p^{2r}$ before attempting the all-$r$ proof.

### Strict Bare-Form Anti-Smuggling Audit

Testing candidate cross-domain analogies by stripping vocabulary (*Stage A*) and demanding an exact operator isomorphism (*Stage B*):

| Candidate Analogy | Bare Operator Test (Stage A $\to$ B) | Verdict |
|---|---|---|
| **ML Weight Quantization / Sphere Packing ($E_8$)** | Base-$p$ carry valuation $\nu_p\binom{2k}{k}$ is an ultrametric non-Archimedean norm on $\mathbb{Z}_p$; quantization error is an Archimedean $\ell_2$ Voronoi covering radius. No triangle-inequality-preserving map connects them. | **KILLED (vocabulary smuggling)** |
| **Wilkinson Floating-Point Conditioning** | Denominator bound $\lfloor \log_p(p-2+2k(p-1)) \rfloor \le k$ controls $p$-adic pole convergence of Euler primitives; Wilkinson analysis bounds Archimedean rounding magnification $\kappa(A)\epsilon$. Distinct topologies and operators. | **KILLED (superficial similarity)** |
| **Block Schur Complement / Gaussian Elimination** | Splitting $J(\mathcal{C}_6) \sim E_3(+1) \times E_3(-1)$ is an exact direct-sum decomposition of a commutative Frobenius endomorphism on $H^1_{\mathrm{dR}}$ via an involution, not a non-commutative Schur complement $D - B A^{-1} C$. | **KILLED (wrong operator)** |
| **Dwork–Cartier Frobenius Crystals on Laurent Constant Terms** (Beukers–Vlasenko / Mellit–Vlasenko) | $\operatorname{CT}(G X^{np^r})$ is literally a Frobenius-matrix entry on a finite-rank $\mathbb{Z}_p$-module with Gauss–Manin connection; $Q_a^{(k)} = \det(1 - p^k \Phi_E L)$ is the exact Tate-twisted characteristic polynomial. | **SURVIVES (exact isomorphism)** |

---

## 4. Mandatory Seven Anti-Hype Reflection Answers

1. **Causal Reconstruction (What *actually* happened turn-by-turn?):**
   From the solver trace log (211 lines, 17m 35s):
   - *Logical proof dependencies* emerged in the silent `3m 21s` algebraic window (``): constant-term extraction `v = CT(G X^N)` + `PF = -4y`  $\to$ integral pole reduction `(3)-(4)` + formal-group log + high-index $U(h)$ continuity .
   - *Documented workflow interventions* directly changed the mathematical theorems stated: `deep.cpp` (``) immediately forced the $s=6$ product bound down from `2r-1` to `2r-2`; `test.cpp`/`extra.cpp` (``) produced `128` counterexamples preventing a false $p \mid m$ upgrade; `verify_bridge.py`  validated the interior mechanism; and 's symbolic audit closed two Section-2 exposition gaps.
   - *Unmeasured productivity claims:* None made; the `98.35%` prompt-cache hit rate (`6.70M / 6.82M` input tokens, ) is a telemetry fact, not a mathematical quality claim.

2. **Process Attribution (Why did the strategy work, and which exact pivots collapsed the search space?):**
   Four specific pivots drove the breakthrough:
   - *Pivot 1 (``):* Building a fast C++ depth-5 grid *before* proving exposed the $s=6$ `2r-2` drop in 90 seconds.
   - *Pivot 2 (``):* Domain-stripped constant-term inversion $v_{m,s}(N;-4) = \operatorname{CT}(G X^N)$ with $F = -(1+y)^2(1-\alpha z)(1-\alpha/z)$ and $P F = -4y$ reduced a two-variable binomial sum directly to a 1-form $\theta = -G H_\alpha$ on $y^2 = 1-t^s$.
   - *Pivot 3 (``):* Refusing to trust $n \le 3$ and sweeping $n \le 24$ refuted the false $p \mid m$ upgrade (`p=m=13, n=5` hits `[3,5,7,9]`).
   - *Pivot 4 (`probe_inert_digit.py` `Check 4`):* Decomposing `Q0 d_4` vs `Q0 e_4` exposed the exact `p^3` cancellation and revealed the $H^1(2)$ Tate-twist structure behind the inert-prime $\lfloor 5r/2 \rfloor - 2$ staircase.

3. **Failure & Defect Autopsy ("What exactly could this test distinguish?"):**
   - *Survived initial grids (`n <= 3`):* The apparent $p \mid m$ extra-digit upgrade survived all `486` rows of the original `deep.csv` because $n \le 3$ never hit a unit resonance at $p=13$; caught only by expanding to $n \le 24$ (``).
   - *Survived end-to-end binomial replay:* Two subtle Section-2 proof gaps ($t^{sp}$ cancellation in $\alpha^p/\sigma\alpha = R^2$ and the $(2j+1)(p-2)+2h(p-1)$ pole-order bound) could **never** be detected by `deep.csv` or `verify_asd.py`; caught strictly by the manual symbolic audit at .
   - *Horner direction bug :* Caught immediately by exact-oracle parity against `deep.csv`, not by syntax or type checks.
   - *Lean scope boundary:* `CmAsdCore.lean` distinguishes algebraic/polynomial identity errors and finite `mod 125` root omissions, **not** $p$-adic convergence, formal-group continuity, or universal quantifiers over $(m, n, p, r)$.
   - *Linearization blindness (`probe_inert_digit.py` `Check 4`):* `verify_bridge.py` (`\bmod\, p^r`) verifies $d_r \equiv T_r(P\theta) \pmod{p^r}$ accurately, so it **cannot** distinguish the $\lfloor 5r/2 \rfloor - 2$ supersingular boost (which arises from $p^3$-cancellation between `Q0 e_4` and `Q0(d_4 - e_4)` at depth $r=4$).

4. **Structural Implication of the Theorem (Bedrock):**
   The classification exists because $F(t,z;c) = t^s(2+z+z^{-1}) + c$ defines a family of curves whose special fiber $c = -4$ aligns with the hyperelliptic curve $y^2 = 1-t^s$ of genus $g = \lfloor(s-1)/2\rfloor$. Every $p$-adic supercongruence exponent in the entire family (`3r`, `4r-1`, `2r-1`, `\lfloor 5r/2 \rfloor - 2`, `2r-2`, `3r-4`, `4r-10`) is governed by the finite rank $2g$ and Newton-polygon slopes of $H^1_{\mathrm{cris}}$ under Tate twists $Q_a^{(k)} = \det(1 - p^k \Phi L)$ layered over the genus-0 Jacobsthal $H^0(3)$ floor, while the $5$-adic locus collapses to $B_s^*$ because any $c = b + d$ ($d \ne 0$) activates a nonzero Kodaira–Spencer first-order $O(N^2 d)$ slope-2 variation. **Stop at arithmetic-geometric bedrock.**

5. **Pattern & Generality Implication (and Explicit Boundary of Transfer):**
   - *Predicts inside arithmetic geometry:* Any constant-term binomial family $v(N) = \operatorname{CT}(G X^N)$ whose kernel $F(t,z)$ factors quadratically in $z$ over an algebraic curve $C$ will exhibit a Tate-twisted Frobenius tower $\prod_k \det(1 - p^k \Phi_{J(C)} L)$ with ordinary exponent $2r-1$ (irreducible factor), split distinct-trace exponent $2r-2$, supersingular slope-$\frac{1}{2}$ boost $\lfloor 5r/2 \rfloor - 2$, and rigid $p$-adic parameter loci.
   - *Where transfer MUST stop:* Fails whenever (a) $p \mid 2s$ (wild/bad reduction breaks `(4)` and formal-group integrality), (b) $c \notin B_s^*$ (slope-2 perturbation breaks $p^{3r}$), (c) the measure $G$ fails $CG = G$ or $G H_G \in \mathcal{D}$ (`verify_bridge.py` shows `38/40` failures without $G$), or (d) one tries to port $p$-adic carry valuations into Archimedean ML/geometry domains without a metric-preserving functor.

6. **Concrete Falsifiable Open Questions ($\ge 4$, each with a small-scale falsifier):**
   1. **Supersingular Staircase Theorem:** Does $\nu_p(\Delta_r + p^3 \Delta_{r-2}) \ge \lfloor 5r/2 \rfloor - 2$ hold for *every* inert prime $p \ge 5$ ($a_p = 0$), $s \in \{3,4,6\}$, $m \in \mathbb{Z}$, $n \ge 1$, $r \ge 2$?
      *Small-scale falsifier:* Any tuple $(p, s, m, n, r)$ with $a_p = 0$ and $\nu_p(\Delta_r + p^3\Delta_{r-2}) < \lfloor 5r/2 \rfloor - 2$ (e.g., testing $n \in \{1..50\}$, $p \in \{5,7,11,17,19,23,29\}$, $r \le 6$).
   2. **Universal Second Tate-Twist Theorem:** Does $(Q_a^{(2)} Q_a^{(1)} \Delta)_r \in p^{3r-4}\mathbb{Z}_p$ hold for *every* prime $p \ge 5$, $s \in \{3,4\}$, $m \in \mathbb{Z}$, $n \ge 1$, $r \ge 4$?
      *Small-scale falsifier:* Any $(p, s, m, n, r)$ with $r \ge 4$ and $\nu_p(Q_a^{(2)} Q_a^{(1)} \Delta_r) < 3r - 4$ (test $p=5,7,11,13$, $n \le 25$, $m \in \{-p..p\}$).
   3. **Higher-Genus Weil-Polynomial ASD ($s = 5$ and $s = 8$):** Does the Tate-twisted degree-4 Weil polynomial of $J(y^2 = 1-t^5)$ annihilate $\Delta_r$ to order $p^{2r-1}$ when irreducible and $p^{2r-2}$ when split, and does $s = 8$ factor as $Q_{a(E_4)}^{(1)} \cdot Q_{\mathrm{Prym}_2}^{(1)}$?
      *Small-scale falsifier:* Compute $v_{m,5}(np^r;-4)$ at $p \in \{7, 11, 13, 19\}$, $r \le 5$, $m \in \{-1, 1, 2\}$, $n \in \{1, 2\}$ and check the Weil polynomial valuations directly.
   4. **Genus-0 Higher Tower ($s = 2$):** Does $\prod_{k=3}^{K} (1 - p^k L)\Delta_r \equiv 0 \pmod{p^{(K+1)r - \binom{K-1}{2}}}$ (specifically $(1-p^3 L)\Delta_r \in p^{4r-1}\mathbb{Z}_p$, $(1-p^4 L)(1-p^3 L)\Delta_r \in p^{5r-3}\mathbb{Z}_p$) hold for all $m \in \mathbb{Z}, n \ge 1, p \ge 5$?
      *Small-scale falsifier:* Compute $v_{m,2}(np^r;-4)$ at $p=5, 7$, $r \le 6$, $m \in \{-2,-1,1,2,p\}$, $n \in \{1..5\}$ and test $(1-p^4 L)(1-p^3 L)\Delta_r \bmod p^{5r-3}$.
   5. **General Prime $p \ge 7$ $\mathbb{Q}_p$-Locus:** Does the exact $\mathbb{Q}_p$-locus of $\nu_p(\Delta_r) \ge 3r$ ($1 \le r \le R$) equal $\bigcup_{b \in B_s^*}(b + p^{R+2}\mathbb{Z}_p)$ for *every* prime $p \ge 5$, or do primes $p \ge 7$ admit extra $p$-adic centers at finite $R$?
      *Small-scale falsifier:* Enumerate all roots of $v_{0,s}(p;c) - v_{0,s}(1;c) \equiv 0 \pmod{p^3}$ and filter by $m=-1$ for $p \in \{7, 11, 13\}$.

7. **Framework Self-Improvement Upgrades (Paired with Planted-Defect Acceptance Tests):**
   1. **Rule Upgrade A — Anti-Small-$n$ Resonance Gate (`n > p` Sharpness Floor):** Whenever a congruence grid exhibits an apparent extra digit on a special subfamily (such as $p \mid m$ or inert primes) for $n \le 3$, automatically require a sweep spanning $n \in \{1, \dots, \max(12, p)\}$ and $r \ge 6$ (on the smallest prime) before classifying the boost as constant vs. slope-changing.
      *Acceptance test:* Plant the main initial `deep.csv` (`n <= 3`) hypothesis *"if $p \mid m$ then $\nu_p(Q_a \Delta_r) \ge 2r$"* AND the hypothesis *"if inert then $\nu_p(Q_0 \Delta_r) = 2r$ for $r \ge 4$"*; the gate MUST falsify the first at $(p,m,n) = (13,13,5)$ and upgrade the second to $\lfloor 5r/2 \rfloor - 2$ at $r = 6, 7, 8$ ($p=5$).
   2. **Rule Upgrade B — Interior-Mechanism Negative Control Gate (`verify_bridge` Standard):** Every written proof of an asymptotic/congruence theorem that extracts an intermediate analytic object ($\theta, P, H_\alpha$) MUST ship a standalone verifier checking the *intermediate* identity directly AND at least one destructive ablation (removing a supposedly essential factor like $G$) that triggers $\ge 50\%$ failures.
      *Acceptance test:* Plant a proof verifier that only checks input-output CSV rows while dropping the measure $G$ from the intermediate bridge; the gate MUST reject the suite until an interior bridge script detects the $G$-removal defect (`38/40` failures in `verify_bridge.py`).
   3. **Rule Upgrade C — Higher-Precision Linearization Residual Check:** Whenever a proof linearizes an exact exponential/crystal operator at $\bmod\, p^r$ and observes systematic excess valuation in the nonlinear total, automatically evaluate the linearized term `e_r` and residual `d_r - e_r` separately to higher precision (`\bmod\, p^{2r+2}`) to test for cross-term cancellation indicating a higher Tate-twist eigenmode.
      *Acceptance test:* Plant `p=5, s=3, m=-1, r=4` where $\nu_5(Q_0 e_4) = \nu_5(Q_0(d_4 - e_4)) = 3$ while $\nu_5(Q_0 d_4) = 5$; the check MUST flag cross-term cancellation and automatically test $Q_a^{(2)} Q_a^{(1)}$.
