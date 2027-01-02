# Depth-2 Discovery Map: Two-Operation `(NOR, ;)` Circuit-Depth Tower, Finite-Depth Survival Tower `N_0(D, d)`, Laver-Table Shadow & Constructive Lawvere–Kunen Wall

**Study Directory:** `two_op_i1_depth_tower_and_laver_shadow/`
**Verifier:** `verify_i1_finite_table_and_depth_tower.py` (pure stdlib exact integer bitmasks; CPU-only; 3-mode byte-identical stdout; `7/7 PASS`, `6/6 TRAPS`; zero bare `assert` statements).

---

## 1. Exact Minimal `(NOR, ;)` Circuit-Depth Ladder & Asymptotic Clone Spectrum (`M1`, `M2`)

On finite transitive models `(D, in)` with `A = P(D)` and parameter-free base `G_0^0 = {in_A, ni_A}`:
- **Exact Clone Growth Spectrum `|G_d^0(D)|` (`M1`):**
  - `V_1 = {0}` (`|A| = 2`): `2 -> 8 -> 16 -> 16` (saturates all `16` relations at `d = 2`).
  - `V_2 = {0, 1}` (`|A| = 4`): `2 -> 9 -> 86 -> 1,442` (`I_A` absent at `d = 2`, born at exact `d = 3`; diagonal sub-identities $\Delta_X \subseteq I_A$ grow `0/16 -> 0/16 -> 2/16 -> 5/16`).
  - **Rank & Branching Stabilization at `d = 2`:** `V_3` drops to `85` (rank-3 collapse $\in_A^4 = \ni_A^4 = \bot$); linear ordinals `ord_3 = 88`, then stabilize at `ord_4 = ord_5 = ord_6 = 87`; pairing-rich `D_7` (`|A|=128`) hits `87`, while branching rank-$\ge 4$ models `D_5^{br} = {0,1,2,3,{1}}`, `D_6^{br}`, `D_7^{br}` (`|A|=32,64,128`) stabilize universally at **`|G_2^0| = 89`**.
- **Exact Minimal `(NOR, ;)` Circuit-Depth Ladder (`M2`, verified 100% semantically exact on `D_7`, `|A| = 128`):**
  - `d = 0`: $\in_A, \ni_A$; `d = 1`: $\neg\in_A, \neg\ni_A$; `d = 2`: $\bot = \in_A \downarrow \neg\in_A$, $\mathbf{1} = \neg\in_A ; \neg\in_A$;
  - **`d = 3` (Exact Minimal Birth of $I_A$):** $I_A = (\ni_A ; \neg\in_A) \downarrow (\neg\ni_A ; \in_A)$ (absent from `G_2^0` for ALL transitive $|D| \ge 2$);
  - **`d = 4`:** $\Delta_0 = (\ni_A ; \mathbf{1}) \downarrow (\mathbf{1} ; \in_A)$; **`d = 5`:** $L = \Delta_D = \neg I_A \downarrow \neg(\in_A ; \mathbf{1})$; **`d = 6`:** $S_1 = \neg\in_A \downarrow (\neg I_A ; \in_A)$ and $S_1^T$;
  - **`d = 8, 10, ...` (Exact `+2` per Singleton Rank Step):** $\Delta_1 = S_1^T ; \Delta_0 ; S_1$ (`d = 8`), $\Delta_{\{1\}} = S_1^T ; \Delta_1 ; S_1$ (`d = 10`);
  - **`d = 14, 18, 22` (Parameter-Free `FO^3` Tarski–Givant Quasiprojections):** Kuratowski tags $K_0$ (`d = 14`), $K_1$ (`d = 18`), and total functional quasiprojections $P$ (`d = 18`) and $Q$ (`d = 22`) achieving **`16/16` exact surjective pairing** on $\mathcal{P}(\{0, 1\})^2$!

---

## 2. Finite-Depth Partial-Homomorphism Survival Tower `N_0(D, d)` & Mostowski Collapse (`M3`, `M4`)

Let $N_0(D, d)$ count all partial $(\downarrow, ;)$-homomorphisms $J_d : G_d^0(D) \to \mathcal{P}(A \times A)$ fixing $\in_A$ that satisfy **every** depth-$\le d$ `(NOR, ;)` equation:
- **`V_1` (`16` candidates):** $N_0(V_1, 0..3) = \mathbf{16 \to 3 \to 1 \to 1}$ (`d = 1` survivors: $\bot, \in_A, \ni_A$).
- **`V_2` (exhaustive over ALL `65,536` candidates!):** $N_0(V_2, 0..3) = \mathbf{65{,}536 \to 65{,}536 \to 17 \to 1}$!
  - **Exact Structure Theorem for all `17` Depth-2 Survivors:** Every single depth-2 survivor has the exact form $M_f(x, y) \iff y \in f(x)$ for a map $f : A \to A$ with $f(0) = 0, f(1) \subseteq 1$, inducing **$J_2(I_A) = \mathrm{Graph}(f)$**.
  - **Explicit Depth-2 Fake Bijection (`T4`):** $J_{\mathrm{swap}}(\ni_A) = (0, 1, 2, 3)$ (swapping $\{0, 1\} \leftrightarrow \{1\}$ while fixing $D_2 = \{0, 1\}$!) satisfies all `133` depth-2 equations on `G_2^0(V_2)`, yields $J_{\mathrm{swap}}(I_A) = (1, 2, 8, 4) \neq I_A$, and **shatters at exact depth `d = 3`** on $\in_A ; I_A = \in_A$!
- **Why Finite Transitive $(D, \in)$ Cannot Host Nontrivial Global $J$ (`M4`):** On `V_2`, all 4 singleton diagonals $\Delta_0..\Delta_3$ appear parameter-free in $G_4^0(V_2)$ at exact depths `[2, 3, 4, 4]`, generating all `16` matrix units $E_{a,b} = \Delta_a ; \mathbf{1} ; \Delta_b$ $\implies \mathfrak{R}_0(V_2) = \mathfrak{R}(V_2) = \mathcal{P}(A \times A)$ (`65,536` matrices) and $|\mathrm{End}_{\downarrow, ;}^{\in}(\mathfrak{R}(V_2))| = 1$ (global period `1`).

---

## 3. Laver-Table Shadow `A_1..A_5` & `(NOR, ;)` Endomorphism Intertwining (`M5`)

Under the finite-model bijection $\mathcal{E}_\lambda \cong \mathrm{End}_{\downarrow, ;}^{\in}(\mathfrak{R}(V_\lambda))$, Laver application $J_1 * J_2$ is governed purely algebraically by the **endomorphism intertwining equation** $(J_1 * J_2) \circ J_1 = J_1 \circ J_2$, which forces left self-distributivity $J_1 * (J_2 * J_3) = (J_1 * J_2) * (J_1 * J_3)$.
- Quotienting an infinite $I_3 / I_1$ embedding $J$ modulo rank $\kappa_n = j^n(\kappa_0)$ yields the finite Laver tables $A_n$ (`|A_n| = 2^n`), verified across **`A_1..A_5`** (`N = 2, 4, 8, 16, 32`):
  - Exact left self-distributivity AND intertwining $L_{a*b} \circ L_a = L_a \circ L_b$ verified on all **`37,448`** triples;
  - Exact periods **`[1, 2, 4, 4, 8]`** (confirming the plateau at `A_3, A_4` before jumping to `8` at `A_5`);
  - Exact canonical quotient epimorphisms $\pi_n : A_{n+1} \twoheadrightarrow A_n$ verified for `n = 1..4`.
- **Obstruction Resolution:** Finite transitive models cannot generate nontrivial Laver tables via global $\mathrm{End}_{\downarrow,;}^{\in}(\mathfrak{R}(D))$ due to `M4` Mostowski depth-collapse; finite shadows arise strictly via (i) rank-quotienting infinite $I_3/I_1$ embeddings (`A_n`) or (ii) bounding circuit depth $d < d^*(D)$ (`N_0(D, d)`).

---

## 4. Complete 5-Rung Algebraic Hierarchy & Constructive Lawvere–Kunen Wall (`M6`, `M7`)

| Rung | Base | Algebra / Condition (Always Fixing $\in$) | Exact Strength (ZFC) |
|---|---|---|---|
| 1 | $V_\lambda$ | Full $\mathcal{P}(V_\lambda \times V_\lambda)$ | $I_3$ |
| 2 | $V_\lambda$ OR $\mathcal{P}(D)$ | Full $\mathcal{P}(V_\lambda^2)$ + WF preservation **OR** finite $\langle \in_A, \Delta_a \rangle_{\downarrow,;}$ ($\ni_A$ deleted!) | $I_2$ |
| 3 | $A = \mathcal{P}(D)$ | Finite $\mathfrak{R}(D) = \langle \in_A, \ni_A, \{\Delta_a : a \in A\} \rangle_{\downarrow,;}$ | $I_1$ |
| 4 | $A = \mathcal{P}(D)$ | $L(V_{\lambda+1})$-definable matrices in $\mathcal{P}(A \times A)$ | $I_0$ |
| 5 | $A = \mathcal{P}(D)$ | Full external $\mathcal{P}(A \times A)$ | **Kunen Wall (`0 = 1`)** |

- **Converse-Deleted Exact Invariant (`M6`, `T1`):** Exact Boolean-atom partition closure of $\langle \in_A, \Delta_0, \Delta_1 \rangle_{\downarrow,;}$ on `V_2` has **`12` atoms** (`2^12 = 4,096` matrices), identically merging rows on $U = A \setminus D = \{2, 3\}$ and strictly omitting $I_A$ and $\ni_A$.
- **Constructive Lawvere–Cantor & Finite 2-Jónsson Kunen Wall (`M7`):**
  - Across all **`66,064`** Boolean matrices on $|A| \in \{2, 3, 4\}$ (`16 + 512 + 65,536`), the `(NOR, ;)` diagonal anti-subset $\Delta_{D_R} = I_A \cap \neg R$ produces **`0` surjections** onto $\mathcal{P}(A)$ (`2^m > m`).
  - Explicit finite **2-Jónsson witness** $F : [4]^2 \to [4]$ hits all `4` values on all **`11/11`** subsets $B \subseteq [4]$ of size $|B| \ge 2$, admitting **`0/256` proper-image homomorphisms** ($2 \le |\mathrm{im}(k)| < 4$; only `4` bijective automorphisms) — exact finite shadow of Kunen's $\omega$-Jónsson obstruction at the sharp threshold $b^k \ge m$ (`2^2 >= 4` passes, `2^2 < 5` fails!).
- **Adversarial Traps (`6/6 CAUGHT`):** `T1` drop $\ni_A$ (`12` atoms, misses $I_A, \ni_A$); `T2` non-transitive $D_{\mathrm{nt}}$ (`I_{\mathrm{ext}} \neq I_A`, nontrivial swap); `T3` unguarded `K0_raw` spurious rows & unordered pair collision; `T4` depth-2 fake bijection `J_swap` passing `133` eqs then shattering at `d = 3`; `T5` AFA non-well-founded 2-cycle (`I_{\mathrm{ext}} = I_2` yet swap survives all depths); `T6` cyclic addition mod `8` breaking Laver LSD & intertwining.
