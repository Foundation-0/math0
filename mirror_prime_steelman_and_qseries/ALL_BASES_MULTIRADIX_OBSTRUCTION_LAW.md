# All-Bases Multi-Radix Obstruction Law in `Z[i]/(q)` and Standalone Cross-Checks

**Mode:** CPU-only, pure Python stdlib exact `int`/`Fraction`, `0` bare `assert`s, `0` host-path leaks, `0 B` stderr, 3-mode byte-identical (`-I -B`, `-I -O -B`, `-I -B -W error`).  
**Oracle:** [verify_all_bases_multiradix_law.py](verify_all_bases_multiradix_law.py) (`472` lines, sha256 `bf0ad0a179702f2ab4b8aed82f696fce9c204b868964d7964d39dc2cdfaf296f`, 3-mode stdout sha256 `4b2de99ca77029db596264b90bd825d2edad7d6f716f533cc4e4327579b3458d`, payload `01ea881439d9`, `5/5 PASS`, `5/5 TRAPS`).

---

## 1. Exact `p`-Independent 3-Channel `Z[i]/(q)` Theorem for ALL Even Bases `B` (`C01`)

For even radix `B >= 2`, odd prime `p | (B + 1)`, and odd prime `q | (B^2 + 1)` (so `q == 1 mod 4` and `i := B mod q` satisfies `i^2 == -1 mod q` in `Z[i]/(q)`), consider the Klein `V_4` quartet `(N_+, R_+, N_-, R_-)` on binary `0/1` endpoints with `k = w - 2` interior exponents.

1. **`p == 1 (mod 4)` Universal Lock (`73/73` checked in `B = 2..250`):** Every weight `w >= 3` is locked to `<= 2/4` distinct `((p|v), (q|v))` vertices across all floors `a mod 4`.
2. **Boundary Lemma 1 (`even a` Universal Lock, `0/220` escapes):** For `p == 3 (mod 4)` and any even floor `a`, `1 + B^a == 2 (mod p)`, `B^{a+1} - 1 == -2 (mod p)`, and reversal `b -> a - b` preserves bit parity (`e -> e, o -> o`). Hence `N_+ == R_+ == -(N_-) == -(R_-) (mod p)` while `N_+, R_+ == 1 (mod 4)` and `N_-, R_- == 3 (mod 4)`. Quadratic reciprocity `(p | -x) = -(p | x)` cancels the mod-4 flip identically, locking all 4 members to equal `(p | v)` (`<= 2/4`).
3. **Boundary Lemma 2 (Guard-Violating `b_1 = 1` on `B == 2 mod 4`, `0` escapes):** Placing an interior bit at `b_1 = 1` flips BOTH `N_+` and `N_-` mod 4 (`1 <-> 3`), locking `(p | v)` across all 4 members and yielding `0` escapes among all `w = 4`-obstructed pairs in `B = 2..250` (including `(1, a-1)` and even floors).
4. **Exact 3-Channel `Z[i]/(q)` Criterion (`220/220` `(B, p, q)` pairs in even `B = 2..250`, `0` mismatches for BOTH `w = 3` and `w = 4`):** On odd `a`, `N_+ == e - o (mod p)` and `R_+, N_- == -(e - o) (mod p)`. For `w = 4` (`k = 2`), `p nmid N_+` kills **exactly** mixed-parity pairs `e = o = 1` (`s = ±(1 ± i)`), leaving only monochromatic pairs `s in {0, ±2, ±2i}` for **every** `p == 3 (mod 4)`. Thus `w = 4` hits `4/4` **iff** at least one `p`-independent `Z[i]/(q)` channel opens:
   - **Ch1 (`a == 1, s = 0`):** `(1 + i | q) != (2 | q)`;
   - **Ch2 (`a == 1, s = 2`):** `q nmid (3 + i)`, `(3 + i | q) = -1`, `(1 + 3i | q) != (2(1 + i) | q)`;
   - **Ch3 (`a == 3, s = 2`):** `q nmid (3 - i)`, `(3 - i | q) != (2 | q)`, `(1 - 3i | q) != (2i | q)`.
5. **Exact Unification with the `M = 120` Conductor Table (`B == 2` vs `8 mod 30`) & Sharpness Beyond the `B <= 36` Heuristic:**
   - At fixed `M = 120` (`p = 3, q = 5`), `q = 5 | N(3 + i) = 10` kills Ch2 & Ch3 identically. Even radices with `3 | B+1` and `5 | B^2+1` split into **`B == 2 (mod 30)`** (`i = 2 mod 5`: `(1+i|5) = (3|5) = -1 == (2|5)` -> **Ch1 CLOSED**, `w = 4` uniquely blocked across all 4 classes mod 120!) vs **`B == 8 (mod 30)`** (`i = 3 mod 5`: `(1+i|5) = (4|5) = +1 != (2|5)` -> **Ch1 OPEN**, zero blocked weights across all 4 classes mod 120!). This single `Z[i]/(5)` symbol explains the `only_w4_blocked = 4` vs `all = 4` split at conductor 120.
   - Beyond `q = 5`, the earlier `B <= 36` heuristic is superseded by the exact 3-channel law: `q == 5 (mod 8)` with `(B + 1 | q) = -1` **escapes `w = 4` via Ch2/Ch3** at `[50, 3, 61]`, `[68, 3, 37]`, `[68, 23, 37]`, `[74, 3, 5477]`, `[76, 7, 109]`.
   - Conversely, `q == 1 (mod 8)` **can obstruct `w = 4`** (`[42, 43, 353]`, `[56, 3, 3137]`, `[98, 3, 113]`) and **both `w = 3` and `w = 4` simultaneously** (`[78, 79, 1217]`, `[120, 11, 14401]`, `[128, 3, 113]`, `[128, 43, 113]` — explaining the `(128, 113)` missing set `{3, 4}`).

---

## 2. New `p = 3` `w = 5` Monochromatic-Triple Exception (`C02`)

At `w = 5` (`k = 3`), monochromatic triples satisfy `e - o = ±3`, which is killed **uniquely by `p = 3`** (`3 | (e - o)`), forcing mixed-parity triples only!
- **Sharp Witness (`B = 62, q = 769`, explaining the `{3, 5}` missing set for `M = 24q`):** Since `62 + 1 = 63 = 3^2 * 7`, we can vary `p` at fixed `(B, q)`:
  - `p = 3`: max vertices by `w in {3,4,5,6,7}` = **`{3: 2, 4: 4, 5: 3, 6: 4, 7: 4}`** (BOTH `w = 3` and `w = 5` obstructed; first odd `4/4` hit at `w = 7`).
  - `p = 7`: max vertices by `w in {3,4,5,6,7}` = **`{3: 2, 4: 4, 5: 4, 6: 4, 7: 4}`** (`w = 5` immediately unlocks!).

---

## 3. Complete Odd-Base `B` Classification & Universal `B == 3 (mod 4)` Lock (`C03`)

1. **All Even Weights Dead:** For every odd `B`, `N_+` has `w` odd terms, so `2 | N_+` for every even `w`.
2. **Universal `B == 3 (mod 4)` `(p|.)` Lock Theorem:** Whenever `B == 3 (mod 4)` and odd `p | (B + 1)`, we have `4p | (B + 1)` so `B == -1 (mod 4p)`. For every odd `w`, every floor `a mod 4`, and **BOTH `p == 1` and `p == 3 (mod 4)`**, QR gives `(p | -x) == (p | x)` on the quartet residues mod `4p`, locking all 4 members to identical `(p | v)` (`<= 2/4` on `(p, q)` forever; verified across all `6` odd-prime-carrying bases in `B = 3..39`, `0` violations).
3. **`B == 1 (mod 4)` Odd-Weight Spectrum:**
   - `B = 21 (p = 11, q = 13)`: `{3: 4, 5: 4, 7: 4}` (`w = 3` already hits `4/4`);
   - `B = 5 (p = 3, q = 13)`: `{3: 3, 5: 4, 7: 4}` (`w = 3` obstructed, `w = 5` hits);
   - `B = 17 (p = 3, q = 5)`: **`{3: 2, 5: 3, 7: 4}`** (double odd obstruction at `w = 3, 5`; opens at `w = 7` on `(p, q)`, and adding the fixed-`chi_8 = +1` face constraint pushes first hit to `w = 9`, matching `n == 7 mod 8`).

---

## 4. Standalone Cross-Checks (`C04`) and Negative Traps (`C05`)

The verifier is completely self-contained: `C04` and `C05` require no external data files, subprocesses, or network access.

### `C04` Standalone Multi-Radix and Conductor-120 Cross-Checks
1. **Channel Character Identities (`0` mismatches across all primes `q == 1 mod 4`, `q < 1000`):** The 4-point `flips(...)` implementations of `Ch1`, `Ch2`, and `Ch3` match their explicit Legendre-symbol channel forms. For `q == 1 (mod 4)` quadratic reciprocity gives `(-1 | q) = 1`, so `(-4 | q) = 1` and `(-2(1+i) | q) = (2(1+i) | q)`, yielding Ch1: `(1+i | q) != (2 | q)`; Ch2: `(3+i | q) = -1` and `(1+3i | q) != (2(1+i) | q)` (with nonzero residues); Ch3: `(3-i | q) != (2 | q)` and `(1-3i | q) != (2i | q)` (with nonzero residues).
2. **Exact Mod-30 Split at `p = 3, q = 5`:** Exhaustive enumeration modulo `120` proves that even radices `B` with `3 | (B+1)` and `5 | (B^2+1)` are **exactly** `B ≡ 2 or 8 (mod 30)` (`[2, 8, 32, 38, 62, 68, 92, 98]` mod 120). For `B ∈ {2, 32, 62, 92}` (`i = 2 mod 5`, Ch1 closed), `brute_max_f2(B, 3, 5, w)` equals `4` for all `w ∈ {3, 5, 6, ..., 13}` and `3` at `w = 4` (unique `w = 4` hole, `zi_formula_w4_4of4 = False`). For `B ∈ {8, 38, 68, 98}` (`i = 3 mod 5`, Ch1 open), every `w ∈ {3, 4, ..., 13}` scores `4` (`zi_formula_w4_4of4 = True`).
3. **Exact `w(127) = 7` Certification:** Exhaustive enumeration of subsets of `H = ⟨2⟩ = {1, 2, 4, 8, 16, 32, 64} ⊆ F_127^*` proves the minimum nonempty zero-sum subset cardinality is `7` (confirming `w(127) = 7` and ruling out NAF weight `2` or an unconditional weight-5 fallback).

### `C05` Five Negative Traps (`5/5` fired)
- `T1`: `B = 50, q = 61` (`q == 5 mod 8`, `(B+1 | q) = -1`) refutes the naive "`(B+1 | q) = -1` always obstructs `w = 4`" rule because Ch2/Ch3 opens.
- `T2`: `B = 62, p = 3, q = 769` obstructs `w = 5` (`max = 3 < 4`).
- `T3`: Odd `B = 11` (`3 mod 4`) is locked to `<= 2/4` at `(p, q) = (3, 61)` for `w = 3`.
- `T4`: Odd `B = 17` (`1 mod 4`) at `(p, q) = (3, 5)` obstructs `w = 5` (`max = 3 < 4`).
- `T5`: Exponential-argument non-Bateman–Horn caveat: `P_2(c) = 2^{2c+2} + 2^{c+2} + 1 = (2^{c+1} + 1)^2` for all `c`, so `P_2(c)` is always composite despite a positive finite sieve model.

### Reproduction

```sh
WEIGHTS=0 python3 -I -B verify_all_bases_multiradix_law.py
WEIGHTS=0 python3 -I -O -B verify_all_bases_multiradix_law.py
WEIGHTS=0 python3 -I -B -W error verify_all_bases_multiradix_law.py
```

All three modes exit `0` with `0 B` stderr and byte-identical stdout (`3510` bytes, SHA-256 `4b2de99ca77029db596264b90bd825d2edad7d6f716f533cc4e4327579b3458d`). The script writes no files and passes `WEIGHTS=0` invariance.
