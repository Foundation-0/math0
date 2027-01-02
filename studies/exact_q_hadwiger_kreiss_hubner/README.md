# Exact-Q Hadwiger–Kreiss–Hübner Engines (Plane Chromatic Number Parts VI–VII, Hilbert–Kreiss Exponent, Hübner 2701.00794)

Standalone pure-standard-library Python verifier (`verify_hadwiger_kreiss_hubner.py`, zero binary floats — `int`/`Fraction` only, zero bare `assert`s) certifying three exact-rational results, with 6 checks and 6 adversarial traps, byte-identical output across three strict interpreter modes.

## What is proved

### Part VI & VII Exact-Q Topological/Spectral Engines (Plane Chromatic Number Study)

Source: "The chromatic number of the Euclidean plane is seven" (240-page manuscript), Parts VI–VII (`2612.chromatic-number-of-the-euclidean-plane-is-seven`).

- **Product-square comparison cocycle (Sec. 2.1, Fig. 1, Lemma 41.3):** all `72/72` ideal 3-color product squares satisfying Eq. (1) have exact curl `0`; odd-winding closed walks satisfy $I_W \equiv 2 \pmod 4$. Trap T01: a 4-color Eq. (1) violation produces an exact `+2` curvature defect.
- **Voice Theorem 43.3 / Lemma 44.2 spectral lock:** on the wheel-5 comparison block $B_k = J_{2k} - P_{2k}$ (`k = 1..5`), exact rational rank/nullity certifies the minimal polynomial and eigenspaces `{2k-1: 1, +1: k, -1: k-1}`; `k >= 2` forces `nullity = 1` (constants only) vs `k = 1` giving `B_1 = I_2` with `nullity = 2` (period-2 antipodal exchange, valence 10). Trap T02.
- **Proposition 44.6 spheres:** constructive exact verification of both the 72-vertex sphere (`12×10 + 60×5`, `E=210`, `F=140`, $\chi=2$, `0` center-center edges) and the 84-vertex sphere (`12×11 + 72×5`, `E=246`, `F=164`, $\chi=2$, `0` center-center edges). Trap T03: at center valence 12 the angle defect hits `0` (`12×30° = 360°`, `4×75° + 60° = 360°`, $\chi = 7k - 21k + 14k = 0$), an infinite flat torus collapse.
- **Corollary 3.2 slab** threshold $h^2 = 3/7$ and exact SAT coloring of the Moser spindle ($\chi = 4$: no 3-coloring, at least one 4-coloring).

**Scope note (honest boundaries):** Corollary 4.1's finite 7-chromatic unit-distance graph is deduced non-constructively via de Bruijn–Erdős compactness (any explicit example requires ≥ 10,690 vertices and ≥ 245,511 edges), and Parts I–IV rely on external SAT/table boundary reductions. Neither is replayed here; only the Parts VI–VII engines listed above are certified.

### Exact-Q Hilbert–Kreiss Exponent Upgrade

Source: `Zer0codestuff/fast-matrix-multiplication`, `results/exact-hilbert-kreiss-exponent` (`PROOF.md`).

- Eliminates all `57` bare asserts and float tolerances of the upstream verification script: 100% zero-float `int`/`Fraction` arithmetic.
- **`19/19`** symbolic identities of `PROOF.md` certified in an exact multivariate polynomial ring $\mathbb{Q}[\mathrm{vars}]$ (Lemmas 1–2, Eq. (6), Eq. (11), Eq. (12)). Trap T05: omitting the conjugate perturbation breaks the exact threshold $D^2(1-b) = 1$ into $D^2(p/2) = 1/(1-b^2) > 1$ for all $b \in (0,1)$.
- **`192`** exact all-radii $\mathbb{Q}[s]$ polynomial-minor certificates across the three Pythagorean Kreiss pairs $(d, K) \in \{(3/5, 5/4), (4/5, 5/3), (12/13, 13/5)\}$ ($N = 4..24$), proving $K(T) \le K$ for every radius $s \ge 0$ and every angle simultaneously, plus the `5`-smooth `J = 60` Lemma-1 sharp extremizer. Trap T04: exact $b(5/3) = 8/9$ passes all rational `LDL*` pivots while over-exponent $b = 99/100$ and the unlocalized $K = 1$ shift fail with strictly negative pivots.

**Scope note:** the companion Lean 4 formalization (reported 9,356 lines, standard axioms) is an external report, not locally compiled; infinite-dimensional compactness arguments remain outside finite rational verification.

### Closed-Form Proof of Hübner `2701.00794` & Universal Harmonic–Arithmetic Mean Gap

Source: Hübner, `hexagonmath.org/2701.00794` (4D simplex involution).

- **Closed integral:** exact bivariate polynomial algebra in $\mathbb{Q}[x,y]$ certifies $\det(D\phi) = (a_1 a_2 + a_2 a_3 + a_3 a_1)/M^3$ and $a_1 a_2 + a_2 a_3 + a_3 a_1 \equiv u_1 u_2 u_3$; with $S_3$ symmetry this closes $\int_\Delta a_i a_j / M^3 \, du = \tfrac{1}{3} \cdot \tfrac{1}{2} = \mathbf{1/6}$ exactly (previously left unverified).
- **Universal 4-line identity:** $\mu - H = \mathbb{E}[(Y-H)^2/Y]$, giving $\frac{\mathrm{Var} + (\mu-H)^2}{Y_{\max}} \le \mu - H \le \frac{H}{\mu}\frac{\mathrm{Var}}{Y_{\min}}$, which implies Hübner's $1/(18 S)$ sandwich bound $\frac{V}{18 S \max Y_i} \le C_* - C \le \frac{V}{18 S \min Y_i}$ plus a strictly sharper slack for every non-constant $Y$ (verified over 125 rational $(Y, p)$ configurations).
- **Trap T06:** the $\mathbb{Z}^4$ regular tetrahedron and its orthogonal lift `(0,2,2,1)` both have $V = 0$ (all opposite edge products $= 72$), while the in-plane shear `(1,2,2,0)` breaks cross-ratio symmetry strictly: $V = 1/4050 > 0 \implies C < C_*$.

## Files

| File | Purpose |
| --- | --- |
| `verify_hadwiger_kreiss_hubner.py` | Pure stdlib exact-rational verifier (798 lines): 6 checks, 6 traps, zero floats, zero bare asserts |
| `DISCOVERY_MAP_HADWIGER_KREISS.md` | Full discovery map with per-source results, traps, and honest scope notes |
| `README.md` | This file |

## Reproducing verification

```bash
# Exact verifier in three strict modes (byte-identical output, empty stderr)
python3 -I -B verify_hadwiger_kreiss_hubner.py > out1.json
python3 -I -O -B verify_hadwiger_kreiss_hubner.py > out2.json
python3 -I -B -W error verify_hadwiger_kreiss_hubner.py > out3.json
diff -u out1.json out2.json && diff -u out1.json out3.json
sha256sum out1.json out2.json out3.json
# Expected: all three SHA-256 = de6f094181ee9cd3855c2dc7c8d852939b99e3be5e27e61ffa418d2f09fbd1df
# Expected payload: checks_passed 6/6, checks_failed 0, traps_fired 6/6
```

## Attribution

1. "The chromatic number of the Euclidean plane is seven" — `2612.chromatic-number-of-the-euclidean-plane-is-seven` (Parts VI–VII engines audited here).
2. `Zer0codestuff/fast-matrix-multiplication` — `results/exact-hilbert-kreiss-exponent` (`PROOF.md`, upstream `verify.py` upgraded to zero-float exact rationals).
3. Hübner — `hexagonmath.org/2701.00794` (integral closed and sandwich theorem proved universally here).
