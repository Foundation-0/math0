# Exact Universal Even-Spectrum Cayley Classification, PG(2, 19) Arcs, Jump #3, and the Q8-CFI Modulator Law

Pure-Python stdlib exact-arithmetic verification (`int` and `Fraction` only, zero floats,
zero bare asserts). Run:

```
python3 -I -B verify_universal_spn_son_cayley_g28_jump3_q8cfi_tw_law.py
```

This writes `results.json` next to the script. Output is deterministic and byte-identical
across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`. All 10/10 exact
checks and 12/12 adversarial traps pass.

## Breakthrough 1: Universal ALL-n zero-inversion pole-free even-spectrum Cayley classification

For any compact skew-Hermitian even-spectrum `X` in `su(N)` (all odd power traces vanish),
the Newton sums `P_m = (-1)^m Tr(X^{2m})/2` yield Cayley denominator coefficients
`c_{2k} >= 0` with strictly positive total `s_n = sum c_{2k} >= 1`, giving exact
zero-inversion pole-free Cayley formulas for every `n`: even `N = 2n` (`Sp(n)`, `SO(2n)`)
and odd `N = 2n + 1` (`SO(2n+1)`). Certified across `Sp(1..4)` (dims `3, 10, 21, 36`)
and `SO(3..8)` (dims `3..28`), with explicit rational `Sp(3)` and `Sp(4)` Newton-sum and
polynomial-coefficient execution schedules exported in `results.json`.

- 36D `sp(4)` subset `su(8)`: `8436/8436` zero symmetric cubic traces, vanishing odd
  power traces, and strict two-round maximality `[63]*27`.
- Strict maximality of every `so(3..8)` in `su(N)` and every `sp(2..4)` in `su(2n)`.
- Non-compact `su(2,2)` admits a pole-admitting `3 x 10D` triad of cubic-free
  subalgebras (`sp(1,1)` Killing rank 10, `sp(4,R)` rank 10, Poincare `iso(1,3)` rank 6),
  each admitting real eigenvalue `+1` (Cayley poles), in contrast to the compact
  pole-free case. Fixed-`a` accidental `det = 1` traps hold in `u(4)` (`a = 2/3`) and
  traceless `su(5)` (`a = 1/3`).

## Breakthrough 2: PG(2, 19) k = 12 non-Ramanujan arc, exact Jump #3 g(22) = 26, and W(2, 8)

- An internal-point half-conic+2 complete `12`-arc in `PG(2, 19)` (`10/12` points on a
  conic) refutes the `q = 23` non-Ramanujan threshold: the exact centered integer
  Rayleigh quotient `110719327647/11314277740` exceeds `R_FL(132/41)` (`z > 0`,
  `disc > 0`). By contrast the `k = 11` external-point conic+2 arc, the worst arcs in
  `PG(2, 13, 16, 17)`, and an exhaustive `S_4`-reduced `PGL(3, q)` census of
  `PG(2, 7..11)` (`903/903` complete arcs: `7/7`, `9/9`, `29/29`, `858/858`) are
  exact-`Z` Bareiss-certified strictly Ramanujan with zero exceptions.
- The lossless `E <= 2` excess cascade for `n = 11..22`
  (`[259, 296, 331, 343, 333, 279, 213, 106, 50, 16, 2, 0]`) proves exact
  `g(19..21) = [22, 23, 24]` and exact Jump #3 `g(22) = 26` (`E = 3` witness
  `V0 = 14, V1 = 12`), with verified upper-bound witnesses `g(23) <= 27`,
  `g(24) <= 28`, `g(25) <= 30`, `g(29) <= 34`, `g(30) <= 36`.
- The periodic Legendre witness `p = 1069` certifies `W(2, 8) >= 7485` on `[0, 7483]`
  (breaking at `7484`); genuinely non-automatic Cobham `s_2(n) ^ s_6(n) mod 2` reaches
  `max_AP = 14` on `[0, 1024]`; and the 6-AP-free `P = 226` admits a `2^7 = 128`
  mixed-block monochromatic antichain in `[0, 907]`.

## Breakthrough 3: Exact universal separation law k_sep(Q_8-CFI(G)) = mod_{tw <= 2}(G)

Across 8 bases (`K_3`, `K_4`, `Prism_3`, `K_{3,3}`, `Q_3`, `V_8`, `P_10`, `H_14`) the
exact series-parallel modulator `mod_{tw<=2}(G) = min{|S| : tw(G - S) <= 2}` matches
non-hashed `2-WL` separation everywhere, refuting the naive `k_sep = tw - 2` law:

- `Q_8-CFI(Q_3)`: `N = 512`, `tw = 3`, `mod = 2`, identical `GF(2,3,5,7)` ranks
  `[128, 174, 176, 176]`; exact non-hashed 1-pin `2-WL` stabilizes blind
  (`259 == 259`) while 2-pin `(0, 192)` splits (`681 vs 684`).
- `Q_8-CFI(P_10)` (Petersen): `N = 640`, `tw = 4`, `mod = 2`, ranks
  `[160, 219, 220, 220]`; adjacent 2-pin `(0, 64)` stabilizes blind (`1422 == 1422`,
  `tw(P_10 - {0,1}) = 3`) yet non-adjacent 2-pin `(0, 128)` splits
  (`2132 vs 2134`, `tw(P_10 - {0,2}) = 2`).
- `Q_8-CFI(H_14)` (Heawood): `N = 896`, `tw = 5`, `mod = 3`, ranks
  `[224, 306, 308, 308]`; the first 2-pin `2-WL` (4-WL shadow) blind non-abelian
  `Q_8`-CFI pair, distance-transitive across all `91/91` base pairs, with `18/18`
  verified `896`-vertex `Z(Q_8)` gauge-push bramble isomorphisms certifying 1-pin and
  2-pin `2-WL` blindness across all `400,960` vertex pairs.

## Files

- `verify_universal_spn_son_cayley_g28_jump3_q8cfi_tw_law.py`: the exact-arithmetic verifier.
- `results.json`: fresh output of the verifier, byte-identical across the 3 run modes.
- `SHA256SUMS.txt`: SHA256 checksums of all files in this directory.
