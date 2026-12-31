# Adversarial Cross-Family Audit: High-Dimensional Divisor Tower & Matrix Lift Bounds

**Verdict: `PASS_WITH_CAVEATS`**. No mathematical or computational gap found. Every lemma,
ramification step, pole order, genus calculation, matrix inequality, execution check and
citation was attacked and survived. The caveats below are scope / prior-art limitations
(already disclosed by the authors), not correctness defects.

Auditor: independent skeptical referee (algebraic geometry / coding theory / matrix analysis).
Environment: `CPU-only`, `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, Python 3.14.8,
Lean 4.37.1 (`$HOME/.local/bin/lean`, `leanchecker`). Independent verifier: `audit_independent.py`
(zero shared code, pure standard library, exact `Fraction`/integer arithmetic, **0 bare asserts**).

---

## 0. Coverage manifest (files read in full)

| File | Lines | Read |
| --- | --- | --- |
| `deliverable/FINDINGS.md` | 24 | 1–24 |
| `deliverable/README.md` | 30 | 1–30 |
| `deliverable/divisor_tower.md` | 122 | 1–122 |
| `deliverable/matrix_bounds.md` | 120 | 1–120 |
| `deliverable/open_conjectures_triage.md` | 47 | 1–47 |
| `deliverable/verify_divisor_tower.py` | 197 | 1–197 |
| `deliverable/verify_conjecture_strike.py` | 174 | 1–174 |
| `deliverable/run_all.py` | 96 | 1–96 |
| `deliverable/HighDimDivisorTower.lean` | 336 | 1–336 |
| `deliverable/SHA256SUMS` | 9 | 1–9 |
| `raw_t0/kolin_target/TARGET.md` | 63 | 1–63 |
| `raw_t0/kolin_target/AUDIT.md` | 89 | 1–89 |
| `raw_t0/kolin_target/COUNTEREXAMPLE.md` | 163 | 1–163 |
| `raw_t0/kolin_target/verify.py` | 325 | 1–325 |
| `scratchwork/{bat,bmv,tomar,ye}.txt` | n/a | cited passages |

Source cross-checks: `bat.txt` (Lemma 4.2, Remark 4.3, Thm 4.4), `bmv.txt` (Thm 1.5, eq. 1.4),
Homma arXiv:1108.4975 PDF (Thm 3.2, fetched), CONJECTURES.md @ `be01691` (entries 24/26, fetched).

---

## 1. Line-by-line proof audit: Artin–Schreier tower `y_i^q − y_i = (x^q−x) y_{i−1}`

### 1.1 Irreducibility of degree `q = p^r` at EVERY step (the commission's central warning)
The extension `F_i = F_{i−1}(y_i)`, `y_i^q − y_i = f_i`, is the *standard generalized*
Artin–Schreier extension with full translation group `F_q` (since `F_q ⊆` constant field).

At the unique pole `P_{i−1}` with `v(f_i) = −t_i`, `gcd(t_i,p)=1`: any place above with index
`e` forces `q·v(y_i) = −e·t_i`, hence `q | e·t_i`, hence `q | e`; with `e ≤ [F_i:F_{i−1}] ≤ q`
this gives `e = q`, degree `q`, residue degree 1, a unique rational place `P_i`. **Irreducible
of degree `q` at every step, for every prime power `q = p^r`.

Not only prime `p`.**
`audit_independent.py` enumerates `{e ∈ 1..q : q | e·t_i} = {q}` for all `q ∈ {2,3,4,5,8,9,16}`, all steps. 

### 1.2 Exact pole orders by induction
`i=1`: `y_1^q−y_1 = x^{q+1}−x²`, pole `q+1 ≡ 1 (mod p)`. `i=2`: `(x^q−x)y_1` has pole
`q·q + (q+1) = q²+q+1 ≡ 1 (mod p)`. General: `t_i = s_0 + S·H_i`, `H_i = 1+q+⋯+q^{i−1}`;
rational base `s_0=1, S=q` gives `t_i = H_{i+1} = (q^{i+1}−1)/(q−1) ≡ 1 (mod p)`, coprime to `p`.

No hidden AS substitution reduces the pole order: the dominant term `h·y_{i−1}` has pole
`q^i + t_{i−1} = t_i` strictly exceeding `t_{i−1}`, so no cancellation. Confirmed exactly. 

### 1.3 Wild different `d = (q−1)(t_i+1)` for `q = p^r`: RIGOROUSLY verified
The commission asks whether `(q−1)(m+1)` holds only for prime `p`.

**It holds here for all
`q = p^r`** because this specific extension has a *single ramification break*: for every
nontrivial translation `σ_c: y ↦ y+c`, choose Bézout `qA − tB = 1`, `0<B<q`, `gcd(B,p)=1`;
the upper uniformizer `π = π_lower^A y^B` satisfies `v(σ_c(π)−π) = 1 + v((1+c/y)^B − 1) = t+1`
(since `v(c/y)=t` and `B` is a `p`-unit).

Thus `G_0=⋯=G_t = Gal` (order `q`), `G_{t+1}=1`,
and Hilbert gives `d = (t+1)(q−1)`. Hasse–Arf is consistent (single integer break). `audit_independent.py` verifies the Bézout identity, `gcd(B,p)=1`, and change-order `qA−(B−1)t = t+1`
for every step.

**Independent cross-check for char 2** (`q=2,4,8,16`): factor `y^q−y = A^{∘r}`,
`A(z)=z²+z`, into `r` quadratic steps each of pole `t`, different `t+1`; transitivity gives
`(2^r−1)(t+1) = (q−1)(t+1)`. Both methods agree.

(For odd `p` the `p`-step composition does
*not* reproduce `y^q−y`, so the single-break argument is the correct general proof; the
deliverable uses it correctly and only claims the quadratic factorization for `q=16`.)


### 1.4 Hurwitz genus, splitting, and `N(F_k) = q^{k+1}+1`
`2g_i = q·2g_{i−1} + (q−1)(t_i−1)` (equivalent to `2g_i−2 = q(2g_{i−1}−2)+(q−1)(t_i+1)`). Iterating: `2g_k + S·H_k = 2b·q^k + (q−1)(s_0−1)H_k + S·k·q^k`. Rational base:
`2g_k + D = 1 + k·q^{k+1}`, `D = H_{k+1}`. Sample `q=16,k=3`: `(D,g,s,N)=(4369,96120,5,65537)`,
`2g=192240`. Confirmed.

Finite `F_q`-places split completely (`h=0` there at every level,
`q` simple rational roots); non-rational `x` is inert at level 1 (`Tr_{F_{q²}/F_q}((x^q−x)x)
= −(x^q−x)² ≠ 0`, so RHS outside the AS image). `audit_independent.py` confirms inertness over `F_{q²}`
for `q=2,3,4,5`. `P_∞` unique and rational. Hence `N = q·q^k + 1 = q^{k+1}+1` exactly.

Brute-force affine counts over `F_q^{k+1}` give `q^{k+1}` for `q=2(k≤8),3(≤6),4(≤5),5(≤4),8(≤3),9(≤3),16(≤2)`. 

### 1.5 `dim L(G_k) = k+2`, full generation, `D/g → 0`, BAT Remark 4.3 / BMV / Homma hypotheses
Monomial weights `w_i = q^{k−i}t_i` are distinct mod `n=q^k` (reduce mod `q` successively);
`n < w_1 < ⋯ < w_k = D < 2n`, so no product of two generators fits and the basis is exactly
`1, x, y_1,…,y_k` → `dim = k+2`, and these generate `F_k`. `(k−1)D < 2g_k` → `D/g < 2/(k−1) → 0`. `N/D = (q−1)+2/D → q−1` from above.

**Upper bound** (vanishing-order count): for each rational
`P`, `#{lines: ord_P ≥ j} ≥ H_{s−j}` (codim `≤ j` by successive residues); negative orders
bounded by `e_P = ord_P(G)`; per line `Σ_{P rat}(ord_P(u)+e_P) ≤ D`. The `e_P` terms cancel,
giving `N·L_s ≤ D·H_s` for **arbitrary** `G` (effective or not), then `(s−1)N ≤ (q−1)(s+1)D`
via `2H_s ≥ s(s+1)`, so `limsup N/D ≤ q−1`.

**Homma attribution verified correct:** Homma
Thm 3.2 coefficient at projective dimension `r=s−1` is `(q−1)(q^s−1)/(q(q^{s−1}−1)−(s−1)(q−1))
= H_s/L_s` (algebraic identity confirmed in `audit_independent.py`), i.e. exactly `N·L_s ≤ D·H_s`;
the `(s−1)N ≤ (q−1)(s+1)D` form is the authors' own relaxation.

**Projective consequence:**
`|G|` gives a birational map to a geometrically integral degree-`D` curve with `≥ N` rational
points → `D(q) ≥ q−1`; with BMV Thm 1.5(1) `D(q) ≤ q−1` (confirmed in `bmv.txt`) → `D(q)=q−1`. All BAT Remark 4.3 auxiliary hypotheses (small degree, generation, single rational support,
`N−1` places away from `G`) and the cap witness `C_q(ℓ,η)` sandwich are satisfied. 

### 1.6 Second Garcia–Stichtenoth tower construction
Over `F_16`, `r=4`, even `m`: `R=4^{m−1}`, base genus `b=(2^m−1)²<4R` (GS 1996 formula, cited;
`m=2` case `g=9` re-derived from scratch in `audit_independent.py` via 4 simple poles of `x_1^4/(x_1^3+1)`,
each different `3·2=6`).

12 trace-complement values, each fibre 4 roots in `Ω` (brute-confirmed);
`U` = 11 values, `S=11R`, `y_0=1+(x^{16}−x)u`, `s_0=33R+1=3S+1`, `gcd(S,s_0)=1`. RR jump
`17R>2b−2`. Window `k=2a`, `v=16^a`, `D=v·t_a`: `15D=Y+(484R+15)v`, `4D<3Rv²`, weights strictly
decreasing with gap `484R+15`, `2·min(w)>D`, tail basis `1,y_a,…,y_{2a}` (`dim=a+2`).

Generation:
`h=(y_{a+1}^{16}−y_{a+1})/y_a`, backward substitution, index divides `gcd(S,3S+1)=1`. Base-coefficient
exclusion via pigeonhole (`12R` places over omitted value, 16 fibres → `d≥3R/4`; `4D<3Rv²` forces
`d=0`). `D/g→0` uniformly in `m`. All confirmed for `m=2..10, a=3..7`. 

---

## 2. Conjectures 24 & 26 matrix bounds (`matrix_bounds.md`, `verify_conjecture_strike.py`)

- **Minor count / universality.** Reduction `Z[ω]→F_4` is a ring hom; a minor nonzero mod 2 lifts
  to a nonzero Eisenstein integer with `|·|²∈Z_{≥1}`; `det W_k≠0` → all `σ_i>0`, `Σlog λ_i≥0`. Cauchy–Binet on principal minors of `M*M`: `∏(1+λ_i/B) ≥ Z(B)=Σ_j p_j(N²/B)^j/(j!)²`. The
  argument depends only on `W_k`, hence holds for **every lift, arbitrarily large entries**.

- **`p_2 = (2/3)(1−(5/8)^k)`**: per-coordinate step char. fn `3/4+(ζ+ζ²)/8 = 5/8`. Confirmed by
  independent `F_4` enumeration (`k=2:13/32, k=3, k=4`). - **`p_3`**: normalize first row/col, outer-product steps on `(Z/3)^4`, 64-step convolution,
  `det = α^{a+d}+α^{b+c}+α^a+α^b+α^c+α^d` (char 2). Independent enumeration matches for `k=2,3,4`;
  `p_3(1)=0, p_3(2)=9/64` (all 16 3×3 minors of `W_2` invertible).

- **`p_j (j≥4)` Fourier lower bound**: surviving characters `(2^h+2(−1)^h)/3`, per-coordinate
  factor `≤(1+2^{−h})/2`, `E z_X² ≤ V`; torus-meets-subspace `≤3^{j−c}`, Cauchy–Schwarz
  `Δ≤z√(u(1−u))`, product `F` convex+decreasing → Jensen `p_j ≥ F(√V)`. Re-derived independently.

- **Scalar certificates**: `H(y)=a(y−1)−(a−u)log y−log((B+y^d)/(B+1))≥0`, `u=d/(B+1)`;
  `H(1)=0`, `H''(1)=a−d²B/(B+1)²>0`; `P(y)=H'·y(B+y^d)` signs `+,−,+,−` (Descartes → exactly 3
  positive roots), minima at 1 and last root, bracket lower bound `>0`. `T_d/N ≥ 1+L/a`.

**All 26 certificates re-verified** with independent interval-log (60-term atanh, own reduction)
  and 50-step bisection: nuclear `k=3..15`, depth 3 `k=6..10`, depth 4 `k=6..8`, depths 5–8 `k=7`. `k=15` gives `T_2/N ≥ 2.893547 > √8 ≈ 2.8284` (target confirmed).

- **Uniform all-depths**: Kearns–Saul (`x≥0`, constant `c/2`) + exponential remainder (`x<0`,
  `c≥1/(B+1)` for `B≥4`); `d²(T_d/N−1) ≥ L/c`; target `d²(2^{k/(4d²)}−1)` decreasing in `d`. Re-verified `k=1..6` (depth 3 for `k≤5`, depth 5 for `k=6`; nuclear `k=1,2`). The hypothesis
  `c≥1/(B+1)` is checked in the sound direction (`ln B ≤ (B−1)/2` via rigorous log upper bound).

- **Coverage table** (depth 3→10, 4→8, 5–8→7, ≥9→6) matches certificates + uniform exactly. - **No edge case / sign error / normalization gap / missing lift found.** 20736 concrete `k=1`
  lifts brute-checked (`T_2^{10}>2^{11}`); no counterexample. Asymptotic `T_d ≥ N+(2/C_d−o(1))N^{2/d}j^{1−2/d}`
  scalar estimate audited (ratio bounds on `y<1`, `1<y≤R`, `y>R`). Sound. 

---

## 3. Existing code, Lean 4 proof, checksums (re-run independently, not trusted from logs)

| Check | Command | Result |
| --- | --- | --- |
| Checksums | `sha256sum -c SHA256SUMS` | 9/9 **OK** |
| Divisor verifier ×3 | `python3 -I -B / -I -O -B / -I -B -W error verify_divisor_tower.py` | PASS, identical output (360 rational + 144 T2 cases) |
| Matrix verifier ×3 | same flags, `verify_conjecture_strike.py` | PASS, identical output |
| Runner ×3 | `python3 -I -B / -I -O -B / -I -B -W error run_all.py` | `ALL_CHECKS_PASSED` each |
| Lean compile | `lean -j2 -o …olean HighDimDivisorTower.lean` | 0 errors/warnings |
| Fresh kernel | `leanchecker --fresh -v HighDimDivisorTower` | replay **exit 0** |
| Axioms | `#print axioms` (9 theorems) | `{propext, Classical.choice, Quot.sound}` only |
| Shortcut scan | grep `sorry/admit/axiom/native_decide/unsafe/partial/opaque` | only `#print axioms` commands |
| Independent verifier ×3 | `audit_independent.py` under all 3 flags | `AUDIT_INDEPENDENT_PASS`, **byte-identical** output |

**Lean scope / vacuity audit.** Theorems `jetBound, genus, rationalData, rationalLimit,
windowData, windowGenusRatio, localIndex, capWitness, finiteFactor` (+ helpers) faithfully encode
the genus recursion, the counting implication `N·mass≤D·geom ⇒ N(s−1)≤(q−1)D(s+1)`, degree
estimates, the Bézout-witnessed ramification index (`localIndex`, non-vacuous: hypotheses
satisfiable), and the arbitrary cap witness.

No `sorry`, no smuggled axiom, no vacuous/tautological
statement, no hidden weakening. `sample` decides `(4369,192240,65537)`. Geometric inputs (curve
construction, Riemann–Roch, GS base genus, AS/Hurwitz theorems) are **outside** the formalization
and disclosed as such in README. No overclaim of formalization scope. 

---

## 4. Independent verifier `audit_independent.py` (zero shared code)

Rebuilds GF(2,3,4,5,8,9,16) by tuple-polynomial arithmetic (GF(16) via `x⁴+x³+1`, *different*
from the deliverable's `x⁴+x+1`), validates field axioms; brute-force rational counts; `F_{q²}`
fibre inertness; pole-order/irreducibility enumeration; single-break Bézout different + char-2
quadratic transitivity; Hurwitz genus.

**Weierstrass semigroup gap-count genus** (independent of the different formula) cross-checked
against Hurwitz; weight-basis dimension; jet/Homma identities; T2 fibres + `m=2` scratch genus
+ window identities; independent `F_4` minor enumeration, `p_2/p_3`, Fourier bounds, interval-log,
all 26 certificates + uniform `k=1..6`; 20736 concrete `k=1` lifts.

**6 tampered negative controls** (wrong genus, wrong point count,
wrong different, sabotaged certificate slope, wrong `p_2`, corrupted `W_k`) all correctly rejected. Result: `AUDIT_INDEPENDENT_PASS`, 3-flag byte-identical parity. 

---

## 5. Novelty / prior-art caveats (verified, not fabricated)

- BAT Lemma 4.2 / Remark 4.3 / Thm 4.4 transcriptions match `bat.txt` exactly (Thm 4.4:
  `g≤m(m−1)ℓ+m(2r+1)`, `D−1=m(s−2)+r`). BMV Thm 1.5(1) `D(q)≤q−1` and definition (1.4) match `bmv.txt`. - Homma arXiv:1108.4975 Thm 3.2 coefficient confirmed; attribution correct (see §1.5). - CONJECTURES.md @ `be01691`: entry 24 begins L934, entry 26 L1007 (anchors correct); statements
  match.

N0 baseline confirmed: entry 24 prior `k≤9` (det-Frobenius KKT), entry 26 prior `k≤4`
  uniform with first failures `k_0(3)=8,k_0(4)=7,k_0(5)=6,k_0(6)=6`. The deliverable's ranges
  (nuclear `k≤15`, uniform Schatten `k≤6`, depth 3 `k≤10`, depth 4 `k≤8`, depths 5–8 `k≤7`)
  genuinely exceed these.

- Tomar arXiv:2612.00720 **v7** Thm 4.5 (circuit-cost bound over fields) and Ye arXiv:2612.05835
  Prop 10.9 (nuclear norm for bounded-coefficient circuits) confirmed in local extracts; the
  deliverable correctly notes neither implies a bound on every complex lift, and that v7 updates
  the snapshot's v3 discussion. Kearns–Saul (arXiv:1405.4496) is established prior work.

- **Priority is NOT established** (authors hedge: "remains unverified", "does not establish
  priority"). The exact value `D(q)=q−1` and the finite matrix ranges are *candidates* for novelty. 

## 6. Caveats (scope / prior-art, not correctness)

1. **Partial formalization.** Lean certifies only the arithmetic from geometric inputs; curve
   construction, Riemann–Roch, the GS base genus formula, and AS/Hurwitz/Kummer theorems are
   written proofs relying on standard published results (Stichtenoth 3.7.10, GS 1996). Disclosed. 2.

**Axiom base.** The Lean package uses the full standard Lean core axiom set including
   `Classical.choice` (via `by_cases` in `finiteFactor`), transparently reported; not the stricter
   `propext`+`Quot.sound`-only subset. No `sorry`/`native_decide`/smuggled axiom. 3. **Priority unverified.** No independent peer review prior to this audit; novelty searches are
   non-exhaustive.

The unbounded matrix conjectures (24/26 for all `k`) remain open. 4. **T2 base genus** for `m≥4` is taken from the published GS formula (only `m=2` re-derived here). 

## 7. Conclusion

Every mandatory adversarial check passed. The Artin–Schreier wild-ramification formula
`(q−1)(m+1)` is genuinely valid for `q=p^r` in this single-break setting; all pole orders, genus
recursions, splitting counts, dimensions, generation arguments, matrix minor counts and scalar
certificates are correct; all execution/checksum/Lean checks reproduce cleanly with 3-flag parity;
citations are accurate.

**No gap found.** Verdict `PASS_WITH_CAVEATS` reflects only the disclosed
scope and prior-art limitations above. 
