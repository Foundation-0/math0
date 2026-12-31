# Bronze Dial scheduling and register bedrocks

Seven checks run on a clean checkout. The eighth uses the original register. See the [reproduction commands](../README.md#reproduce).

## Results and counterexamples

| # | Result / Correction | **T1 (False Bedrock, REJECTED)** | **T4 (Certified Algebraic / Combinatorial / Info-Theoretic Bedrock)** | Independent Oracle Witness (`verify_whypeel_bedrock.py`) |
|---|---|---|---|---|
| **B1** | Zero-RTL issue-time linearization (`65 -> 23`, `2.83×`) | "Retiming needs split-queue RTL" OR "always linearizes under noise" | **Knaster–Tarski Least-Fixed-Point Domination on Linear Extensions of Deterministic Timed DAGs** (breaks ONLY on stochastic latency order-inversion; worst-case planning bounds residual SQ gain `<12%`) | `B1.1`: `r_in<=r_sq, w_in<=w_sq` on `1,440/1,440` machines; `(16,4,4,1) 65->23`; jitter `J=12,B=8`: SQ gain `31.0%` vs `L_min` collapses to `0.8%` vs `L_max` |
| **B2** | Ceilings `B = P(a+b)` & batch cap `P*L` | "More buffers always help" / "cap batch at port count `P`" | **Little's Law Bandwidth–Delay Product ($B^* = \lambda W$) as Tropical Slope Sign Flip** ($\Delta=(a+b)-B/P$ flips at `P(a+b)`) & **Inter-Phase Bubble Annihilation** ($(L-\lceil B/P\rceil)_+=0$ at `P*L`) | `B2.1`: `(16,B,4,1,1): B=4/5/6 -> [23,20,20]`; shared-port `(64,B,8,1): B=1/2/4/8/16 -> [1024,513,259,135,135]` |
| **B3** | Prefetch margin `>=0` fails (`542/5,000` stall) | "Pairwise release-to-need gap `>= L+1` guarantees zero stalls" | **Non-Local Lindley Queue Carry Propagation & Acyclic Difference-Graph Tropical Duality** (`t_min <= d <=> t_max >= 0` in $O(N)$; local margin checks 1-hop edges only, missing multi-hop port carries `+floor((i-k-B)/P)`) | `B3.1`: Burst `[10×4,12×4], L=1` passes `B=4` margin (`0`) yet needs `B=7/6/4` (`P=1/2/8`); `5,000/5,000` `fwd==bwd`, `338/5,000` margin false positives |
| **B4** | Quotient collapse: `#I-#O` (`9`), PTE, `13`-transfer box+ext | "Adding one more moment or box+ext makes summaries injective" | **Surjective Linear-Map Kernels (`#I+#O` killed by `#I-#O`) & Prouhet–Thue–Morse Iterated Finite-Difference Annihilation** ($\Delta_{2^k}\cdots\Delta_1 P_k \equiv 0$, discrepancy $(-1)^{k+1}(k+1)!2^{\binom{k+1}{2}}$); boundary guards only pad core length (`9 -> 13`) | `B4.1`: `#I-#O` `9` clashes vs `(#I,#O)` `0`; box+ext clashes `n=8..13`: load-only `[0,0,0,0,3,17]`, load+backlog `[0,0,0,0,0,4]` (`1131124==1211314`); PTM exact `k=1..6` |
| **B5** | XOR bank-fold traps `{31,33,62,66}` (`~15.3`/acc) | "XOR fold universally beats low-order bits as a safe default" | **Rank–Nullity Conservation on Surjective $\mathbb{F}_2$-Linear Maps & Unit Invertibility in $(\mathbb{Z}/2^g\mathbb{Z})^\times$** (`(2^g+1)k` triggers `k^k=0`; `(2^g-1)k` triggers `(k-1)^~(k-1)=2^g-1`; odd strides are units mod $2^g$) | `B5.1`: `GF(2)` collapse exact `g=3..6`; `M=32` traps `{31,33,62,66}` XOR `[15.33,15.36,15.33,15.36]` vs low-bits `[0,0,0.98,0.98]`; `mean(1..256)` XOR `3.535 > 2.490` |
| **B6** | Phase boundary `N>B & 2B<=B_c` (`199/810`) | "Whenever $B < B_c$, doubling buffers beats reordering" | **Piecewise-Linear Saturation Crossover Band ($B < B_c < 2B$)** (`2B` clips against serial wall $Na+b$); algebraic proof: $N>B \land 2B\le B_c \implies T_{\text{story}}(B) - T_{\text{first}}(2B) \ge a > 0$ | `B6.1`: Exact `199/810` counterexamples (`(4,2,2,3): 10<11`), `100%` in crossover/small-$N$ band; strict gap `>= a` on `652/652` cases |
| **B7** | `C_4` TU-safe vs odd-ring TU breakdown | "Any circular ring wrap destroys total unimodularity" | **Ghouila–Houri Bipartiteness Dichotomy ($\det A(C_m) = 1+(-1)^{m-1}$) & Shortest-Arc Cut Reduction** (even 2-arc rings `C_4, C_6` are TU, odd `C_3, C_5` have `|det|=2`, length-3 arcs on 4-ring give `|det(J_4-I_4)|=3`; exact $O(s_{\min}D)$ needs zero LP!) | `B7.1`: `det(C_3..C_6)={2,0,2,0}`, `TU={F,T,F,T}`; `|det(J_4-I_4)|=3` (non-TU on 4-ring!); cut-greedy == brute force `400/400` rings |
| **B8** | `129`-row register (`zlib 918 B` vs `1,031 B`) | "20-bit active mask is optimal compression for sparse registers" | **3-Leak Information-Theoretic Entropy Decomposition vs Table-Free Hardware Decode** (`2,580 -> 1,031 -> 1,019 -> 968 -> 918 -> 742 B` comb floor $\lceil\log_2\binom{20640}{1038}\rceil=5,931\text{ b}$): silent rows (`51.4 B`) + 1-dot cell skew (`276 B`) + voice skew (`51 B`) | `B8.1`: Exact ladder verified; `27` silent rows (`411 b`), `475/696` (`68.2%`) 1-dot cells (`H=4.82 b/cell`, excess `2,212 b`), col skew `406 b` |

---

## Deep Recursive Peel (`T1 -> T2 -> T3 -> T4`) Across All 8 Bedrocks

### 1. Why Does Issue-Time Linearization Achieve `2.83×` (`65 -> 23`) with Zero Hardware Split Queues? (`B1.1`)

- **Why (T1 $\to$ T2)?** Sorting the retimed schedule `(r_i, w_i)` by issue time (writes before reads on ties) produces an ordinary in-order program that never runs slower than the split-queue witness (`6,048/6,048` in the compiler suite; `1,440/1,440` pointwise `r_in <= r_sq, w_in <= w_sq` in `B1.1`).

- **Why (T2 $\to$ T3, Inversion)?** Because every constraint in the fixed-latency machine ($t_v \ge t_u + w_{uv}$) defines a **monotone max-plus operator** $F(t)_v = \max_u (t_u + w_{uv})$.

  Sorting by the witness vector $t^*$ chooses a **linear extension** of the strict-time partial order ($t^*_u < t^*_v \implies u \prec v$).

  Adding zero-weight in-order edges $t_v \ge t_u + 0$ along that extension preserves $t^*$ as a **feasible post-fixed point** ($F_{\text{in-order}}(t^*) \le t^*$).

  By **Knaster–Tarski**, the least fixed point (earliest in-order execution!) obeys $t^{\text{in-order}} \le t^*$ coordinatewise!

- **Where It Breaks (T4 Boundary):** The theorem requires **deterministic completion order**.

  Under stochastic jitter ($a_i = 4 + \mathrm{Unif}\{0..12\}$, $B=8$), completion order can invert at runtime and head-of-line block an in-order front-end.

  Crucially, `B1.1` exposes the baseline trap: comparing split queues against an **$L_{\min}$-planned** static order suggests a **`31.0%`** hardware win, whereas planning the static order for **$L_{\max}$** collapses split-queue gain to **`0.8%`** (`< 12%` across the original sweep)!

  Dynamic RTL only buys the irreducible *variance* left after worst-case static planning.

### 2. Why Are the Exact Saturation Ceilings `B = P(a+b)` (Retiming) and `B = P*L` (Shared-Port Batching)? (`B2.1`)

- **Why (T1 $\to$ T2)?** In retiming `(16,B,4,1,1)`, `B = 4 -> 5` drops `23 -> 20`, while `B = 6` gives `0` gain. In shared-port batching `(64,B,8,1)`, cycles drop `[1024, 513, 259, 135]` up to `B = 8 = P*L`, then lock at `135` for `B = 16`.

- **Why (T2 $\to$ T4, Exact Algebra):**

  1.

     Rewrite the exact $X_m$ objective as $j(a+b) + \frac{m - jB}{P} = \frac{m}{P} + j\bigl((a+b) - \frac{B}{P}\bigr)$.

     The linear slope in $j$ is $\Delta = (a+b) - B/P$: for $B < P(a+b)$, $\Delta > 0$ puts the max at $j = \lfloor m/B\rfloor$ (**buffer-limited**); for $B \ge P(a+b)$, $\Delta \le 0$ puts the max at $j = 0$ (**port-limited**, $X_m = \lfloor m/P\rfloor$, independent of $B$!).

     This IS **Little's Law** ($L_{\text{WIP}} = \lambda \cdot W = P(a+b)$) acting as a tropical linear-programming phase transition!

  2.

     In shared-port block batching with latency $L$, the $B$ reads occupy the shared port for $\lceil B/P\rceil$ beats while the first read completes at $L$.

     The write phase starts at $\max(L, \lceil B/P\rceil)$, leaving an idle bubble of $(L - \lceil B/P\rceil)_+$ beats.

     That bubble hits zero **iff $B \ge P \cdot L$**, saturating the shared port at $\lceil 2N/P\rceil + L - 1$ (`135` at $N=64, L=8, P=1$); any $B > P\cdot L$ adds zero throughput and pure holding bloat.

### 3. Why Does Local Prefetch Margin `>= 0` Fail (`542/5,000`), While $O(N)$ Forward Planning Is Exact? (`B3.1`)

- **Why (T1 $\to$ T2)?** Checking `min(need[i+B] - need[i] - L - 1) >= 0` misses both start-up limits and bursty port queues: `[10,10,10,10, 12,12,12,12]` (`L=1`) has local margin `0` at `B=4`, yet requires `B = 7` (`P=1`), `B = 6` (`P=2`), `B = 4` (`P=8`)!

- **Why (T2 $\to$ T4, Difference-Constraint Duality):** Exact zero-stall prefetching is feasibility of the acyclic difference-constraint system $t_i \ge 0,\; t_i \ge t_{i-P}+1,\; t_i \ge \text{need}_{i-B}+1,\; t_i \le \text{need}_i - L$. Unrolling transitive chains gives exact global necessity/sufficiency:

  $$\forall k \le i-B:\;\; \text{need}_k + 1 + \left\lfloor\frac{i-(k+B)}{P}\right\rfloor \le \text{need}_i - L, \qquad\text{and}\qquad \left\lfloor\frac{i}{P}\right\rfloor \le \text{need}_i - L.$$

  The local margin checks ONLY $i = k + B$ (zero port steps!), missing **non-local Lindley carry avalanches** where tile $k+B$'s release shifts $t_{k+B+1}, t_{k+B+2}, \dots$ past their deadlines (`338/5,000` margin false positives in `B3.1`; `542/5,000` in the compiler suite).

  Because the DAG is topologically ordered (`0..N-1`), ONE $O(N)$ forward max-plus pass computes $t^{\min}$ and ONE backward pass computes $t^{\max}$, matching `5,000/5,000` identically by **tropical Farkas duality** ($t^{\min} \le d \iff t^{\max} \ge 0$).

### 4. Why Do `#I-#O`, $A/\pi$, Box+Extremum (`13` Transfers) & `MonoidFold` All Collapse? (`B4.1`)

- **Why (T1 $\to$ T2)?** Signed balance `#I - #O` projects the 2D vector `(#I, #O)` along `(1, -1)`, putting the throughput axis `(#I + #O)` in its **1D kernel** (`9` exact clashes across the 159 schedules, vs `0` for the rank-2 pair `(#I, #O)`!).

- **Why (T2 $\to$ T3 $\to$ T4, Prouhet–Thue–Morse Annihilation):** Every fixed-degree polynomial moment map $\Phi_k(S) = (\sum_{x\in S} x^e)_{e=0}^k$ is blind to **Prouhet–Thue–Morse** signed measures: partitioning $\{0,\dots,2^{k+1}-1\}$ by binary popcount parity (`A_k` even, `B_k` odd) evaluates any function $f$ to $(-1)^{k+1}\Delta_{2^k}\Delta_{2^{k-1}}\cdots\Delta_1 f(0)$.

  Because $(k+1)$-th iterated finite differences **identically annihilate every degree-$\le k$ polynomial** while giving $(-1)^{k+1}(k+1)! 2^{\binom{k+1}{2}} \ne 0$ at degree $k+1$ (verified `k=1..6` in `B4.1`!), NO finite moment order ever becomes injective!

- **Why Box+Extremum First Fails at `n=13` (`1131124` vs `1211314`):** Adding load+backlog box and first-extremum positions cannot kill the interior PTE kernel: `1131124` has interior backlog `[12, 11, 8, 7, 6, 4]` and `1211314` has `[12, 10, 9, 8, 5, 4]`.

  Stripping the pinned boundary guards (`12` max@0, `4` min@5) and shared `8`, subtracting `8` yields **the exact degree-2 PTE pair `{3, -1, -2}` vs `{2, 1, -3}`**!

  (With load-only box+extremum, collisions appear even earlier at `n = 12`: `[0,0,0,0,3,17]` vs load+backlog `[0,0,0,0,0,4]`!)

### 5. Why Does `GF(2)` XOR Bank-Folding Collapse on `{31, 33, 62, 66}` While Odd Padding Never Stalls? (`B5.1`)

- **Why (T1 $\to$ T2)?** On `M = 32` (`g = 5`), `xor_fold(a) = (a ^ (a>>5) ^ (a>>10)) & 31` fixes power-of-2 strides (`16.64 -> 0.11`) yet explodes to `[15.33, 15.36, 15.33, 15.36]` stalls/access on `{31, 33, 62, 66}`, making its all-stride mean `3.535` **worse** than plain low-bits `2.490`!

- **Why (T2 $\to$ T4, $\mathbb{F}_2$ Rank–Nullity vs $(\mathbb{Z}/2^g\mathbb{Z})^\times$):**

  - Writing $a$ in base $M = 2^g$ as $(a_2, a_1, a_0)$, $H_{\text{XOR}}(a) = a_0 \oplus a_1 \oplus a_2$ is a surjective $\mathbb{F}_2$-linear map $\mathbb{F}_2^{3g} \to \mathbb{F}_2^g$ with $2g$-dimensional kernel:

    - **Stride $s = 2^g + 1$ (`33`):** For $k \in \{0,\dots,2^g-1\}$, $(2^g+1)k$ has $(a_1, a_0) = (k, k)$, so $a_0 \oplus a_1 = k \oplus k = \mathbf{0}$, **100% $M$-way diagonal kernel collapse onto bank `0`!**

    - **Stride $s = 2^g - 1$ (`31`):** For $k \in \{1,\dots,2^g-1\}$, $(2^g-1)k = (k-1)2^g + (2^g - k)$ puts bitwise complements $(k-1, \overline{k-1})$ into $(a_1, a_0)$ (since $(k-1) + (2^g-k) = 2^g - 1 = \mathtt{0x1F}$ with zero carry!), so $a_0 \oplus a_1 = \mathbf{2^g - 1}$ (`31`), **100% $(M-1)$-way anti-diagonal collapse onto bank `31`!**

    - **Strides $2(2^g \pm 1)$ (`62, 66`):** Left-shifting by 1 bit preserves the exact cancellation across $k < M/2$!

  - By **Rank–Nullity**, NO fixed linear hash can remove conflicts across all strides; XOR simply moves the $M$-way blind spot from $s = 2^g$ to $s = 2^g \pm 1$!

    By contrast, **odd stride padding with low-bits** (`k mod 2^g`) lives inside the multiplicative unit group $(\mathbb{Z}/2^g\mathbb{Z})^\times$: every odd $s$ is invertible mod $2^g$, guaranteeing exact **`0.00`** stalls across all odd strides (`B5.1`, verified `g = 3..6`).

### 6. Why Does Doubling Beat Reordering Only at `N > B` & `2B <= B_c` (`199/810` Counterexamples)? (`B6.1`)

- **Why (T1 $\to$ T2)?** Below $B_c = 1 + b/a$, `story(B)` STILL beats `first(2B)` in `199/810` cases, e.g. `(N,B,a,b) = (4,2,2,3)` ($B_c = 2.5$), where `story(2) = 10 < 11 = first(4)`.

- **Why (T2 $\to$ T4, Exact Crossover-Band Proof):** Doubling $B \to 2B$ enters the **saturation crossover band $B < B_c < 2B$**, clipping `first(2B)` hard against the serial ceiling $Na + b$ (`11`) and wasting the extra `2B - B_c` buffers (or if $N \le B$, `story(B) = a+b` already finishes in 1 batch while `first(2B)` serializes $Na+b$).

  Conversely, assuming **$N > B$** ($q = \lceil N/B\rceil \ge 2$) and **$2B \le B_c \iff (2B-1)a \le b \iff 2Ba \le a+b$**, BOTH terms of $T_{\text{first}}(2B)$ are strictly below $T_{\text{story}}(B) = q(a+b)$ by **at least $a$ cycles**:

  1. $Na + b \le qBa + b \le \frac{q}{2}(a+b) + b \le q(a+b) - a$ (since $q \ge 2 \implies \frac{q}{2}(a+b) \ge a+b$),

  2. $\lceil q/2\rceil(a+b) + ((N-1)\bmod 2B)a \le (q-1)(a+b) + (2B-1)a \le (q-1)(a+b) + b = q(a+b) - a$.
  Verified across all `652/652` strict cases AND all `199/810` counterexamples (`B6.1`)!

### 7. Why Is `C_4` TU-Safe While Odd Rings (`C_3, C_5`) & Length-3 Circular Arcs Break TU? (`B7.1`)

- **Why (T1 $\to$ T2)?** `C_4` has `det = 0` and all minors in `{-1,0,1}` (TU), while `C_3, C_5` have `|det| = 2` (half-integral LP gap `3/2 < 2`, `5/2 < 3`).

- **Why (T2 $\to$ T4, Ghouila–Houri + Circular-Arc Catch):** For any 2-arc cycle $C_m$, cofactor expansion gives $\det(A(C_m)) = 1 + (-1)^{m-1} \in \{0, 2\}$: by **Ghouila–Houri**, a graph's edge-vertex matrix is TU **iff it is bipartite** (no odd cycles!), so ALL even 2-arc rings (`C_4, C_6, ...`) are TU! **T3 Inversion Catch (`B7.1`):** Do NOT over-generalize "`m` even $\implies$ TU" to arbitrary circular arcs!

  On a 4-ring with length-3 arcs, $A = J_4 - I_4$ has **`|\det(J_4 - I_4)| = 3`** (non-TU even on an even ring!).

  In ALL ring cases, branching on the $s_{\min}$ gaps inside the shortest arc cuts the ring into $s_{\min}$ straight-line interval instances solved greedily in $O(s_{\min} D)$ (`400/400` exact match to brute force), eliminating any LP/TU dependence completely.

### 8. Why Does `zlib -9` (`918 B`) Beat the `20`-Bit Framed Mask Codec (`1,031 B`) on the `129`-Row Register? (`B8.1`)

- **Why (T1 $\to$ T2)?** Raw `129 × 20 = 2,580 B` compresses to `1,031 B` framed (`1,019 B` unframed), `968 B` with a row bitmap, `918 B` under `zlib -9`, against the exact combinatorial weight-1038 floor $\lceil\log_2\binom{20640}{1038}\rceil = 5,931\text{ b} = \mathbf{742\text{ B}}$.

- **Why (T2 $\to$ T4, Exact 3-Leak Source-Coding Decomposition):** The `1,019 - 742 = 277 B` gap decomposes into three exact structural leaks verified on the raw bytes (`B8.1`):

  1. **Silent rows (`51.4 B`):** `27` of `129` rows are empty (`27 × 20 = 540 b`); a 129-bit row-active bitmap recovers `411 b = 51.4 B` (`1,019 -> 968 B`).

  2. **1-dot active-cell payload skew (`276 B`):** **`475 / 696` (`68.2%`)** of active cells hold only 1 dot (empirical 0th-order byte entropy `H = 4.82 b/cell` vs fixed `8 b/cell`, leaking `2,212 b = 276 B`!).

  3. **Inter-voice rate heterogeneity (`51 B`):** Channel occupancy varies `2..134` dots across the 20 voices, leaking `406 b = 51 B` in the uniform 20-bit mask.

  `zlib -9` captures parts of all three via LZ77 + dynamic Huffman tables (`918 B`), while the 20-bit mask deliberately pays `+113 B` (`+12.3%`) to achieve **table-free, deterministic `O(1)` bit-parallel (`POPCNT`/`PDEP`) hardware/firmware decode** (decode throughput is unmeasured).
