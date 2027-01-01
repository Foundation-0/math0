# CURVE389: Parts XX & XVIII Exact Finite-Field / Spectral-Flow Study

**Upstream provenance:** `openai/math` commit `a2bbc6fd` (The-arithmetic-tensor-curve family).
**Verifier:** `verify_curve389_xx_xviii.py` (pure stdlib `int`/`Fraction`, zero bare `assert`s, zero floats in exact claims, 3-mode byte-identical: `-I -B` / `-I -O -B` / `-I -B -W error`, `0 B` stderr, `PYTHONDONTWRITEBYTECODE=1`).

---

## PART XX: All cuspidal L-functions of bounded rank in one quartic point count

**Source:** `XX/paper.tex` (354,710 bytes)

### Extracted bare operator (with file:line citations)

| # | Operator / Statement | Citation |
|---|----------------------|----------|
| XX-1 | Height zeta `Z_S(D+s) = Σ_{z∈S(Z)>0} H(z)^{-D-s}`, `H(z)=max_i z_i` | `XX/paper.tex:214` |
| XX-2 | **Main theorem** `intro:count`: smooth quartic `S/Z` (≅ affine space); `Z_S(D+s)` meromorphic to `Re s > 1/2`; simple pole at `b+1` | `XX/paper.tex:206-234` |
| XX-3 | Pole formula: for each zero `1/2+iy` of `π_j`, poles at `1/2 + 1/(4j) ± i(y+1)` | `XX/paper.tex:227-229` (eq. `intro:two`) |
| XX-4 | "The line `Re s = 1/2` is a natural boundary." | `XX/paper.tex:234` |
| XX-5 | **Quartic graph** `graph:quartic`: `w = 1 - Σ_ℓ Q_ℓ(m,y)² - Σ_{h=1}^P (u_h+v_h-m-1)² + (t-1)(t - Σ_{i=1}^k x_i³)` | `XX/paper.tex:409-412` |
| XX-6 | **Decomposition** `graph:count`: `Z_S(D+s) = ζ(s-b) + Σ_{m≥1} c_m m^{-s} + E(s)`, `E` holomorphic on `Re s > 1-A` | `XX/paper.tex:546-553` |
| XX-7 | Coefficient of `t·x_i³` is `-1`, degree is four | `XX/paper.tex:570` |
| XX-8 | At `t=1` positivity forces all `Q_ℓ=0`, gives `m` choices per pair | `XX/paper.tex:343`, `:414-416` |
| XX-9 | At `t≥2` positivity forces `Σ x_i³ ≤ t`; contribution recedes | `XX/paper.tex:591-593` |
| XX-10 | Example: `c_m=-1` for odd `m` gives `Z_S(D+s) = ζ(s-b) - (1-2^{-s})ζ(s) + E(s)` | `XX/paper.tex:607-613` |

### Finite-shadow verifier results (exact `int` only)

**[A] Elliptic curves** `y²=x³+ax+b` (genus 1). Smoothness gate `disc≠0 mod p`, Weil `dev²≤4p`, **independent F_{p²} brute-force count**:

| p | curve | disc | #E(F_p) | a_p | dev²≤4p | #E(F_{p²}) brute | N₂ formula | match | charpoly disc≤0 |
|---|-------|------|---------|-----|---------|------------------|------------|-------|-----------------|
| 3 | y²=x³+x | 2 | 4 | 0 | 0≤12 PASS | 16 | 16 | PASS | -12 PASS |
| 5 | y²=x³+1 | 3 | 6 | 0 | 0≤20 PASS | 36 | 36 | PASS | -20 PASS |
| 7 | y²=x³+1 | 2 | 12 | -4 | 16≤28 PASS | 48 | 48 | PASS | -12 PASS |
| 11 | y²=x³+1 | 8 | 12 | 0 | 0≤44 PASS | 144 | 144 | PASS | -44 PASS |
| 13 | y²=x³+1 | 10 | 12 | 2 | 4≤52 PASS | 192 | 192 | PASS | -48 PASS |
| 17 | y²=x³+1 | 10 | 18 | 0 | 0≤68 PASS | 324 | 324 | PASS | -68 PASS |
| 19 | y²=x³+1 | 5 | 12 | 8 | 64≤76 PASS | 336 | 336 | PASS | -12 PASS |
| 23 | y²=x³+1 | 5 | 24 | 0 | 0≤92 PASS | 576 | 576 | PASS | -92 PASS |

**[B] Genus-2 curve** `y²=x⁵+x+1`. **Smoothness gate `gcd(f,f')=1`**:

| p | #C(F_p) | Smooth? | Weil (if smooth) |
|---|---------|---------|------------------|
| 3 | 4 | **NO** (singular) | SKIPPED |
| 5 | 6 | yes | 0≤80 PASS |
| 7 | 9 | **NO** (singular) | SKIPPED |
| 11 | 8 | yes | 16≤176 PASS |
| 13 | 15 | yes | 1≤208 PASS |
| 17 | 22 | yes | 16≤272 PASS |
| 19 | 16 | yes | 16≤304 PASS |
| 23 | 31 | **NO** (singular) | SKIPPED |

Confirms p=3,7,23 are singular for this curve.

**[C] Plane quartic** `x⁴+y⁴+z⁴=0` in `P²` (genus 3). Weil `dev²≤36p`: **8/8 PASS**.

**[D] NO_FORCED_LINK:** Finite RH (Weil) holds for all **smooth** tested curves. Infinite cuspidal L-zero distribution on `Re(s)=1/2` is **not algebraically forced** by any finite `F_p` point-count data. **NO_FORCED_LINK CONFIRMED.**

---

## PART XVIII: Arithmetic spectral flow and the heights of rational points

**Source:** `XVIII/paper.tex` (267,398 bytes)

### Extracted bare operator (with file:line citations)

| # | Operator / Statement | Citation |
|---|----------------------|----------|
| XVIII-1 | `E=J(Q)⊗C`, dim `r`; `S` = Néron-Tate pairing, `S(P,P)=2ĥ_[0](P)` | `XVIII/paper.tex:202-205` |
| XVIII-2 | **Main theorem** `intro:point`: `D_1` endomorphism of `E` over `R`, **skew for `S`**, simple eigenvalues `λ_1,…,λ_r` | `XVIII/paper.tex:219-222` |
| XVIII-3 | Spectral flow: zeros of `L(u,s)` near origin are `s_j(u)=u·λ_j` | `XVIII/paper.tex:227` |
| XVIII-4 | **Height-sum identity**: `Σ_{j=1}^r ‖P_j‖² = 2ĥ_[0](P)` | `XVIII/paper.tex:236` |
| XVIII-5 | "For every nontorsion `P`, each term is strictly positive." | `XVIII/paper.tex:238`. **FALSIFIED in finite shadow (see below)** |
| XVIII-6 | Displacements imaginary, opposite pairs, one stationary branch if `r` odd | `XVIII/paper.tex:251-253` |
| XVIII-7 | Rank 3: `D_1` rotates a real plane and kills its normal | `XVIII/paper.tex:257` |
| XVIII-8 | `W(u,s)=det(sI-u·D_1)` | `XVIII/paper.tex:446` |
| XVIII-9 | Stationary branch: `P_stat = (I + D_1²/a²)P` | `XVIII/paper.tex:494-495` |

### Finite-shadow verifier results (exact `Fraction` only)

**[A] Rank r=2: EXPLICIT spectral decomposition (non-circular):**

`D = [[0,3],[-3,0]]`, `G = I`. Eigenvalues `±3i`. Eigenvectors `(1,±i)/√2`.

For real `P=(p₁,p₂)`, explicit computation gives:
- `‖P_+‖² = (p₁²+p₂²)/2`
- `‖P_-‖² = (p₁²+p₂²)/2`
- Sum = `p₁²+p₂² = S(P,P)` ✓

Tested on 4 points: `(1,2)`, `(3,1)`, `(1,0)`, `(0,1)`. All PASS, both terms strictly positive.

**[B] Rank r=3: STATIONARY BRANCH. Strict positivity FALSIFIED:**

`D = [[0,2,1],[-2,0,3],[-1,-3,0]]`, `G = I₃`. `ker(D) = span{(3,-1,2)}` (real stationary eigenline, `λ=0`).

- `P = (-3,1,-2)` (proportional to kernel): `D·P = 0` exactly. `S(P,P) = 14`. `‖P_stat‖² = 14`, `‖P_+‖² = 0`, `‖P_-‖² = 0`.
- **Part XVIII line 238 "each term strictly positive" is FALSE** when `P` lies in the stationary branch (possible when `r` is odd).
- `P = (1,1,1)` (not in kernel): strict positivity holds.

This is a genuine **finite-shadow obstruction**: the bare finite-dimensional operator does NOT force strict positivity on all branches. The infinite-dimensional "marked surface" construction may avoid this, but there is **NO_FORCED_LINK** from the finite shadow.

**[C] Spectral flow `s_j(u) = u·λ_j`:**
- r=2: `det(sI-uD) = s² + 9u²`, zeros `s = ±3i·u`, so `s_j(u) = u·λ_j` **CONFIRMED**
- r=3: `det(sI-uD) = s·(s² + 14u²)`, zeros `s = 0, ±i√14·u` **CONFIRMED**

**[D] Matched nulls (non-toothless):**
- `G=I`: `S(P,P) = 5` for `P=(1,2)`
- `G=2I`: `S(P,P) = 10` (changed, test has teeth)
- `D` changed, `G=I`: `S(P,P) = 5` (unchanged, expected since S does not involve D)

---

## Verifier compliance summary

| Requirement | Status |
|-------------|--------|
| Pure stdlib `int`/`Fraction` | PASS: only `sys`, `fractions`, `math.gcd` |
| Zero bare `assert`s | PASS |
| Zero floats in exact claims | PASS |
| 3-mode byte-identical | PASS: `-I -B`, `-I -O -B`, `-I -B -W error` all identical |
| `0 B` stderr | PASS: all modes |
| `PYCACHE=0` | PASS |
| No internal campaign IDs | PASS |
| No model/CLI names | PASS |
| No host filesystem paths | PASS |
| Smoothness gates on all curve counters | PASS |
| Independent (non-circular) F_{p²} counts | PASS |
| Explicit (non-circular) spectral decomposition | PASS |
| Falsifications demonstrated | PASS |

---

*End of study.*
