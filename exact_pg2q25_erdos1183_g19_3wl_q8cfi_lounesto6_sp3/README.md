# Exact PG(2, 25) threshold, Erdos #1183(i) g(1..19), 1-pin 2-WL-blind Q_8-CFI(V_8), tw(Q_4) = 6, Lounesto 6-class, EFE quadrupole, and 21D Sp(3) Cayley

All claims in this directory are certified by one deterministic, pure-stdlib
exact-arithmetic verifier (`verify_pg2q_min_3wl_nonabelian_lounesto6_efe_sp3.py`,
`int` and `Fraction` only: zero floats, zero true division, zero bare asserts).
Running it in three interpreter modes produces byte-identical `results.json`
(10/10 checks PASS, 11/11 adversarial traps rejected):

```sh
python3 -I -B verify_pg2q_min_3wl_nonabelian_lounesto6_efe_sp3.py
python3 -I -O -B verify_pg2q_min_3wl_nonabelian_lounesto6_efe_sp3.py
python3 -I -B -W error verify_pg2q_min_3wl_nonabelian_lounesto6_efe_sp3.py
```

## Discovery 1: PG(2, q) non-Ramanujan complete-arc threshold extended to the prime power GF(25)

- An exact `GF(25)` (`x^2 + 2`) complete **14-arc** violates the Ramanujan
  bound `R_FL(mu)` via the exact centered Rayleigh quotient
  **757467967/54996840** (margin **+2.00**). This is the first prime-power
  obstruction, alongside the prime case `q = 23`. Trap T01 confirms the arc is
  tight: dropping one point breaks completeness and every collinear triple is
  rejected.
- Exact-integer Bareiss (Sylvester) certification proves the `GF(16)` `k = 10`
  complete arc satisfies **7 < lambda_2 < 8 < R_FL** with **44/44** positive
  pivots; trap T02 rejects the tight lower bound `r = 7` at pivot 38.
- Exact Bareiss also certifies Ramanujan complete arcs on `PG(2, 7, 8, 9)`
  (`k = 6, 10, 6`, upper bounds `5, 2, 7 < R_FL`).

## Discovery 2: Erdos-Ulam #1183(i) exact small-n phase transitions through n = 19, plus a W(2, 7) witness

- Excess Monotonicity (`V(S u {m}) >= V(S) + 1` implies `E(n) >= E(n-1)`)
  plus exact exhaustive `E = 0` search (`n = 1..11`) and `E <= 1` prefix
  extension (survivor cascade **62 -> 60 -> 60 -> 55 -> 44 -> 33 -> 12 -> 4 -> 0**
  at `n = 19`) prove
  **g(1..19) = [2..11, 13..20, 22]**: Jump #1 `g(11) = 13` and Jump #2
  `g(19) = 22` (ratio 11/10, witness `01101110010001101001`).
- A one-line periodic Legendre witness at **p = 617** is strictly **7-AP-free**
  (`max_mono_AP == 6`) across all **3,703** elements `[0, 3702]` of `W(2, 7)`;
  trap T03 shows it breaks at `n = 3703` via `(1, 617, 1, 7)`.
- Three genuinely non-automatic sequences beat Liouville's `15` on `[0, 1024]`
  (all with `max_mono_AP == 14`): `liouville(n^2+n+1)`,
  `liouville ^ beatty_sqrt2`, and `liouville ^ thue_morse`.

## Discovery 3: First 1-pin 2-WL (3-WL shadow) blind, GF(2,3,5,7)-rank-blind non-abelian Q_8-CFI pair on the Wagner graph V_8

- Compact `Q_8`-CFI pair on `V_8` (`N = 512`, `deg = 24`, `tw = 4`,
  central-commutator twist `-1 = [i, j]`): 9 verified automorphisms per graph,
  identical `GF(2, 3, 5, 7)` ranks **[128, 175, 176, 176]**.
- Shared-dictionary `0`-pin `2-WL`: `10 == 10` classes (cospectral).
- Shared-dictionary **`1`-pin `2-WL` (3-WL shadow)** stabilizes identically at
  **607 == 607** colors (`31 -> 180 -> 402 -> 600 -> 607 -> 607`).
- Canonical `2`-pin `2-WL` at `(0, 128)` separates at round 3
  (**3692 vs 3778**); `0/65536` `V_4` Albert isotopies map `G0 -> G1`.

## Discovery 4: Exact repairs and 21D Sp(3) Cayley

- **tw(Q_4) = 6 exactly**: subset-DP certifies width `<= 5` is impossible
  (reachable depths `[1, 16, 88, 208, 228, 128, 56, 16, 2, 0]`, terminating at
  depth 9) together with a verified width-6 order; also
  `tw(V_8) = tw(P_10) = tw(K_{4,4}) = 4`.
- **`K_{4,4}` 1-pin 3-WL counting vs support separation**: exact
  orbit-compressed 1-pin 3-WL on `Z_2`-CFI(`K_{4,4}`) (`64^3` triples) splits
  counting at round 2 (**331 vs 333**) while support ties at round 2
  (`331 == 331`) and splits at round 3 (`331 vs 374`).
- **Complete 6-class Lounesto `U(4)/Spin(6)` <-> Dirac-16 classification**:
  `256/256` Gamma orthogonality, Class 4 Flag-Dipole `(1, 0, 0, 2)`, the
  regular-spinor `K^0 = (J_vec . K_vec) / J^0` redundancy (9 of 10 coordinates
  rationally determine the tenth), and the `R -> -R` singular ambiguity that
  negates `M` on Classes 4 and 5.
- **Exact linearized AQUAL EFE quadrupole law**: Legendre series `n = 1..20`
  certifies `[t^n](A_2 - t A_0/3) = 4 b_{n-1}(n-1)(14n-3) / (3(2n-1)(2n+1)(2n+3))`
  (zero at `n = 1`, `10/63` at `n = 2`, strictly above `5/126` at `L = 1`) and
  the closed form **4 t A_2(t) = 5(3 - 2t) A_0(t) - 15 sqrt(1 - t)**.
- **Maximal 21D `Sp(3)` subset `SU(6)` with exact zero-inversion pole-free
  Cayley formula**: `1771/1771` zero symmetric cubic traces
  (`Tr(X) = Tr(X^3) = Tr(X^5) = 0`), 2-round maximality `[35]*14`, and the
  unconditionally pole-free (`denom >= 1`) closed form
  `U = ((1+c_2+c_4-c_6)I + 2(1+c_2+c_4)X + 2(1+c_2)(X^2+X^3) + 2(X^4+X^5)) / (1+c_2+c_4+c_6)`,
  verified over small and large rational 21-vectors with an exact 10-step
  `C^6` norm check. Traps T10/T11 confirm the complement breaks the trace
  conditions and the formula fails when `Tr(X^3) != 0`.

## Files

- `verify_pg2q_min_3wl_nonabelian_lounesto6_efe_sp3.py`: the oracle (all 10
  checks C01-C10 and 11 traps T01-T11).
- `results.json`: fresh output of the verifier, byte-identical across the three
  interpreter modes above.
- `SHA256SUMS.txt`: SHA256 digests of the files in this directory.
