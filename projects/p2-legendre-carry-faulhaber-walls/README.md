# Legendre-Carry Wall Breakdown at $p^2$ and $p^3$

**Author:** Ahraz Arifuddin

For an odd prime $p$, filtering the binomial sequence $S(p^r; m, s, -4)$ by $D_K = \prod_{j=3}^K (\Delta - p^j \mathrm{id})$ drops the $p$-adic valuation below the naive bound $B(K, r) = (K + 1)r - \binom{K - 1}{2}$ by a deficit whose Newton-order bound $\min_d g_p(d) - \lfloor (K + 1)/p \rfloor$ stays nonnegative through twenty consecutive depths at $p = 5$ ($K \le 22$) and forty-four at $p = 7$ ($K \le 46$). This is consistent with the linear floor, conditional on the Newton-order model; direct sequence runs also show the filtered valuation sitting above the floor (for example $p = 5$, $K = 5, 6$ and $p = 3$, $K = 3$). That linear floor fails at $K = p^2 - 2$:

- **$p = 5, K = 23, r = 22$:** naive bound $297$, linear floor $293$, exact valuation **`292`** (unit $2 \pmod 5$), driven by mode $d = 25$ with $v_5(25!) = 6$ and Newton order $g_5(25) = 25 - 6 = 19$. At $K = 24, r = 23$, the valuation is **`316`** (unit $3 \pmod 5$) against linear floor $317$ and naive bound $322$.
- **$p = 7, K = 47, r = 46$:** naive bound $1173$, linear floor $1167$, exact series valuation **`1166`** (mode $d = 49$, $v_7(49!) = 8$, order $41$, unit $3 \pmod 7$).
- **Higher powers ($p^3$):** at $p = 3, d = 27$, $v_3(27!) = 13$ gives order $14$ and carry surplus $4$ over $\lfloor 27/3 \rfloor = 9$, telegraphing at $K = 24 = 3^3 - 3$; at $p = 5, d = 125$, $v_5(125!) = 31$ gives order $94$ and carry surplus $6$, telegraphing at $K = 122 = 5^3 - 3$.

The obstruction is multiplicative rather than additive. Clausen–von Staudt Bernoulli denominators in $\log T(u)$ remain squarefree ($\le p^1$), so the linear $p$-adic staircase never breaks inside the logarithm. Inside $T(u) = \exp(\log T(u))$, however, the $p$-th power $L_p^p / p!$ at degree $d = p^2$ injects an extra factor of $1/p!$ ($v_p(p!) = 1$), governed in general by Legendre's carry identity $(p - 1)\,v_p(d!) + s_p(d) = d$. The exact Newton order is
$$g_p(d) = d - v_p(d!) = \frac{p - 2}{p - 1}\,d + \frac{s_p(d)}{p - 1},$$
whose supporting line $(p - 1)y = (p - 2)x + 1$ matches the $p$-adic exponential convergence radius $p^{-1/(p-1)}$. Replacing the broken linear floor with $G_p^{\min}(K) = \min_{d \ge K + 1} g_p(d)$ turns the full tower into an exact law.

---

## Contents

| File | Role |
|---|---|
| `LegendreCarryWalls.lean` | Pure-`Init` Lean 4 (`v4.36.0`) formalisation — **42 public theorems**, zero Mathlib imports, `#print axioms` empty (`[]`, no `propext`, no `Quot.sound`, no `Classical.choice`, no `sorry`, no `native_decide`). |
| `lakefile.toml`, `lean-toolchain` | Standalone Lake project pinned to `leanprover/lean4:v4.36.0`. |
| `verify_p2_legendre_walls.py` | Self-contained exact integer and `Fraction` verifier (zero floats, zero bare `assert`s), covering `H1`–`H5` and regenerating `P2_LEGENDRE_WALLS_CERT.json` bit-identically across `-I -B`, `-I -O -B`, and `-I -B -W error`. |
| `P2_LEGENDRE_WALLS_CERT.json` | Canonical deterministic JSON certificate for all exact modular sequence runs and power-series checks. |
| `WHY_PEEL_AND_NEIGHBORS.md` | Derivation from `292 vs 293` down to Legendre carries and the $p^{-1/(p-1)}$ radius, plus the five neighbouring findings and open problems. |

---

## Key Results Verified

1. **General Legendre-carry identities (`LegendreCarryWalls.lean`, 42 theorems, `[]` axioms):**
   - `(p - 1) * vpFact p n + digitSum p n = n` for every `p ≥ 2` and `n : Nat`.
   - `digitSum p (p ^ k) = 1` and `(p - 1) * vpFact p (p ^ k) + 1 = p ^ k`.
   - Exact carry surplus over `p^(k - 1)`: `(p - 1) * (vpFact p (p ^ k) - p ^ (k - 1)) = p ^ (k - 1) - 1`, giving surplus `0` at `k = 1`, `1` at `k = 2` (for every `p ≥ 2`), and `p + 1` at `k = 3`.
   - Exact collinearity of `(p^k, order p (p^k))` on slope `(p - 2)/(p - 1)`, exact step drop `order p (p^2) + 1 = order p (p^2 - 1)`, universal $p^2$ and $p^3$ cliff theorems, and exact certificates for `(p=5, d=25, K=23, 24)`, `(p=7, d=49, K=47)`, `(p=3, d=27)`, `(p=5, d=125)`, and genus-1 CM `(p=5, K=23, 24)`.
   - Scope: Lean covers the Legendre/Newton-order arithmetic only. A value such as `292` is `sumRange 3 23 + order 5 25`, and the universal cliff theorems are identities between `order` and `linearFloorOrder`. Identifying these orders with the valuation of the filtered binomial sequence is the Python modular computation.
2. **Genus-1 CM ($s \in \{3, 4, 6\}$) ordinary vs supersingular split:**
   - Rational $2$-torsion forces $a_p$ even. The Hasse bound $|a_p| < 2\sqrt{p}$ then forces $1 - a_p \not\equiv 0 \pmod p$ for every prime $p \ge 7$; the case $p = 5$ is checked directly ($a_5 \in \{0, -2\}$, so $1 - a_5 \in \{1, 3\}$), as in `WHY_PEEL_AND_NEIGHBORS.md`. This is checked for every prime $5 \le p \le 101$. Supersingular Hasse vanishing therefore never suppresses or shifts the $K = p - 1$ wall (confirmed directly at $p = 11$, where all three supersingular curves drop to $171$ vs $172$ at $K = 10, r = 28$).
   - The split appears cleanly in the leading unit modulo $p$ whenever $d = K + 1$ lies on the tropical boundary, multiplying the supersingular unit by $(1 - a_p) \bmod p$. At the CM $p^2$ cliff ($p = 5, m = 0$), $K = 23$ gives $867$ vs floor $868$ with identical unit `2` (off boundary, $d = 25 > 24$), whereas $K = 24$ gives $940$ vs floor $941$ with exact unit split `3` (supersingular $s = 3, 6$) versus `4` (ordinary $s = 4$).
3. **Collinearity vs origin-chord convexity:**
   - Consecutive prime-power segments $(p^k, y_k) \to (p^{k+1}, y_{k+1})$ do **not** decrease in slope; they are strictly collinear with constant slope $(p - 2)/(p - 1)$. Only the origin-anchored chords $(0, 0) \to (p^k, y_k)$ strictly decrease toward $(p - 2)/(p - 1)$. Closest off-power near-misses are precisely integers with $s_p(d) = 2$, sitting at exact height $1/(p - 1)$ above the supporting ray.
4. **$m$-shift antipodes and $s = 2$ wall annihilation:**
   - At $s = 1, p = 5, K = 23, r = 22$, $m = 1$ forces $S(x; 1, 1, -4) = 0$ for odd $x$ (checked for $x = 1, 3, 5, 7, 9$; even $n = 2$ returns to `[292, 2]`), and the tested $m \equiv 1 \pmod 5$ cases ($m \in \{-4, 26, 126\}$, $m \ne 1$) lift cleanly to $292 + v_5(m - 1)$.
   - At $s = 2$, the tested $m \equiv 3 \pmod 5$ cases at $p = 5$ ($m \in \{3, -2, 8\}$, with $K = 24$ run only for $m = 3$) annihilate the entire wall tower through $K = 24$ (jumping $+5$ from $292$ to `[297, 3]` at $K = 23$ and $+7$ from $316$ to `[323, 1]` at $K = 24$), and the tested $m \equiv 6 \pmod 7$ cases at $p = 7$ ($m \in \{6, 13\}$) annihilate $K = 6$ and $K = 13$. At $p = 11$, $m \equiv 2 \pmod{11}$ cancels at $K = 10$ only (the $-1$ wall returns at $K = 11, 12, 13$), and at $p = 13$ no residue class cancels at $K = 12$. Explaining why $p = 5$ and $p = 7$ support full-tower annihilation while $p = 11$ and $p = 13$ do not remains open.

---

## Reproducing the Verification

### Lean 4 (`v4.36.0`)

```bash
lake build
lake env leanchecker --fresh LegendreCarryWalls
```

To verify that every public theorem has an empty axiom footprint (`[]`):

```bash
python3 -I -B - <<'PY'
import re, subprocess
thms = re.findall(r"^theorem\s+([A-Za-z0-9_']+)", open("LegendreCarryWalls.lean").read(), flags=re.M)
src = "import LegendreCarryWalls\n" + "\n".join(f"#print axioms LegendreCarryWalls.{t}" for t in thms) + "\n"
out = subprocess.check_output(["lake", "env", "lean", "--stdin"], input=src, text=True)
bad = [l for l in out.splitlines() if l.strip() and "does not depend on any axioms" not in l]
if bad:
    raise SystemExit(f"unexpected axioms: {bad}")
print(f"OK: {len(thms)} public theorems, 0 axioms")
PY
```

### Exact Python Certificate (`3x -I` parity)

```bash
python3 -I -B verify_p2_legendre_walls.py && sha256sum P2_LEGENDRE_WALLS_CERT.json
python3 -I -O -B verify_p2_legendre_walls.py && sha256sum P2_LEGENDRE_WALLS_CERT.json
python3 -I -B -W error verify_p2_legendre_walls.py && sha256sum P2_LEGENDRE_WALLS_CERT.json
```

All three invocations produce the same byte-for-byte `P2_LEGENDRE_WALLS_CERT.json` with zero warnings.
