# RECEIPT — Holospheric Recursion Phase 2 (Dec 20 2026)

- **Model:** `opencode/subq-savant-1.4-free` · **Corpus:** 410 files / 26,239 lines / 2.76 MB (Dec 14–20) + 4 mid-run Dec-20 breakthroughs (#274, #275, #277, openai/math PR #10 peel).
- **Own oracle:** `verify_holospheric_shots.py` (V1–V6), **374,799 exact integer/rational checks, ALL PASS**.
- **3-mode R4:** `python3 -I -B` | `-I -O -B` | `-I -B -W error` → byte-identical stdout
  **SHA-256 `eaecb879fa1cf36f19dd8eae6f7549fe44974fafb3e1891269d944068976c1a8`**
- **AST hygiene:** 0 floats · 0 `math` imports · 0 bare asserts · 0 `float()` calls.

**Top 4 verified shots**
1. **V1 Henriksson:** all roots of `P_t = 1-tX+tX^24-X^25` on `|X|=1` at 12 rational `t ∈ [-1,25/23]`, off-circle at 8 outside samples; endpoint = discriminant degeneration `(23t^2+25)^2-2300t^2=(23t^2-25)^2`.
2. **V2 Davenport–Minkowski:** exact rank-2 table `2..32`; `μ^3 ≤ n^2` with equality exactly at `n = 8, 27`; `D_9` window `{27,30,31,32}`; non-monotone island `μ(28)=μ(29)=8 < 9`.
3. **V3 Φ₆ braid:** `m^3+1=(m+1)Φ_6(m)`; `gcd(Φ_6(m),Φ_6(2m)) = 7` iff `m ≡ 5 (mod 7)`, `m ≤ 2000`.
4. **V5 Φ₄/Φ₆ × #274 × V2:** plateau cliffs `1 ≤ r ≤ m−1`, break at `r = m` (`n = mΦ_4(m)`, `Z/n = Z/m × Z/(m²+1)`), `m ≤ 600`; `μ(8)=μ(10)=4>μ(9)`, `μ(27)=μ(30)=9>μ(28)=μ(29)`.
   *Also:* V4 Hessenberg spectra (`0/1/0` real modes); V6 PR #10 defect SOS identity, sharp `F = 3/20` at `d=4, k=1, c=1/4`.

- **#1 extreme-frontier strike:** **A — Full BSD `c_r` for `r ≥ 2`** via unnormalized `Z`-lattice / Weil–étale determinant (impact 10 × solvability 6 × kill gate 5 = **300**), **entered through C** (Φ₄/CRT break, **270**, 2-day Pure-`Init` primer); B (`Sym²` RH / Tate dim 3) = 224.
- **Kill gates:** A: rank-2 `389a1` `c_2` ratio rational + window-stable, Tunnell `n ≤ 10^4` refutation; C: `m=6`, exact `μ(222,2,3) ≥ 36`.
- **Files:** `README.md` · `verify_holospheric_shots.py` · this receipt.
