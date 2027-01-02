# Exact-Rational Verification: Klein/Coxeter Locks, AES GF(2^8), 2-adic LTE, and Hexagonal Lattice Bijections

This study is a self-contained exact-arithmetic verification of four independent mathematical claims. One Python script (`verify_klein_coxeter_aes_2adic_hex.py`, standard library only, zero float literals, zero `assert` statements) runs eight checks `C01`–`C08` and eight adversarial traps `T1`–`T8`, every comparison performed with exact `Fraction`/`int` arithmetic. It prints a JSON report to stdout; `results.json` is that report captured verbatim.

## Pillar 1: Klein V_4 mod-24 prime locks and Coxeter A_3/B_3/H_3 group obstruction (C01–C02, T1–T2)

- Exhaustive search over `N = 1..120` proves `(Z/NZ)^x` has exponent at most 2 exactly when `N | 24`, so `N = 24` is the unique largest such modulus: `(Z/8Z)^x ~= V_4` and `(Z/24Z)^x ~= V_4 x C_2 ~= (Z/2)^3`.
- The three Kronecker characters `chi_{-4}`, `chi_8`, `chi_{-3}` generate an exact 8x8 Hadamard matrix `H_8` with `H_8 H_8^T = 8 I_8`, isolating the single square class `{1}` against the seven non-square classes mod 24.
- Algebraic residue locks: every prime `p >= 5` satisfies `p^2 == 1 (mod 24)`; twin-prime starts occupy only `{5, 11, 17, 23} mod 24`; prime triplets `(p, p+2, p+6)` and `(p, p+4, p+6)` lock to `{11, 17}` and `{7, 13} mod 30`.
- Chebyshev race: `pi(X; 24, 1)` lags strictly behind all seven non-square classes through `X = 50,000` (at `X = 50,000`: `619` vs minimum `638`, average `4512/7`), yet the bias is statistical, not algebraic: the mod-4 race crosses exactly at `p = 26,861` with `pi(26861; 4, 1) = 1473 > 1472 = pi(26861; 4, 3)` (trap T1).
- Exact Coxeter Gram determinants over `Q(sqrt(5))` and `Q(sqrt(2))`: `det G(A_3) = 1/2`, `det G(B_3) = 1/4`, `det G(H_3) = (3 - sqrt(5))/8 = 1/(4 phi^2) > 0`, sharply separated from affine `A_2~` (`det = 0`) and hyperbolic `[5,4]` (`det = (1 - sqrt(5))/8 < 0`), with exact Schlafli dihedral cosines for all five Platonic solids.
- Ore's theorem, verified exhaustively over all 60 elements of `A_5`: every element is a single commutator, so `[A_5, A_5] = A_5` and `Hom(A_5, (Z/2)^3) = {1}`. The non-abelian icosahedral group `I_h = A_5 x C_2` has abelianization of order 2 and cannot surject onto an 8-element elementary abelian Galois group; the shared number `120 = |I_h| = lcm(8, 12, 5)` is a coincidence (trap T2).

## Pillar 2: FIPS-197 GF(2^8) AES MixColumns and unipotent vs nilpotent correction (C03–C04, T3–T4)

- An independent exact `GF(2^8)` implementation (polynomial `0x11b`) certifies the FIPS-197 S-box and inverse (`256/256` pointwise agreement), the primitive generator `g = 0x03`, the order-17 subgroup `H_17 = <g^15>`, and the exact 15-coset partition (`|C_0| = 18`, `|C_1..14| = 17`).
- Lemma 1 holds exactly: all 15 coset-conditioned maps are `F_2`-linear and agree pointwise with `S` and `S^-1` on `256/256` inputs. The 2-depth AES-192 S-box tree splits with `0/1024` bit mismatches, and the Proposition 1 survivor probability sums to exactly `1`.
- Precision traps (T3): shifting one coset index breaks the splitting on `1021/1024` states; omitting `{0}` from `C_0` loses `1 - (255/256)^3 = 195841/16777216` of coverage; per-tuple weights are non-uniform with a `C_0^3` spike of `(18/17)^3 = 5832/4913`.
- Exact `F_2` matrix arithmetic proves the fixed-padding AES-256 prefix-sum operator satisfies `Sigma^4 = I_4` with exact order 4, and the 9-round key schedule on `[e0,e0,e0,e0] + PAD128` keeps every odd round key zero with the first active key-schedule S-box at `W_36`.
- Terminology correction (T4): `Sigma` is unipotent (`det = 1`, invertible, `Sigma^4 = I != 0`); it is `N = Sigma + I` that is nilpotent with `N^3 != 0` and `N^4 = 0`. Over `Z` (characteristic 0) the same computation blows up to row `[20, 10, 4, 1]`, so the 9-round zero-S-box trail is strictly a characteristic-2 phenomenon.

## Pillar 3: Constructive model consistency and universal 2-adic LTE separation (C05–C06, T5–T6)

- A headline claim that certain type-theory axioms (`propext`, `Quot.sound`, `Classical.choice`) are disproved commits a category error. On the exact two-element fiber `{1/4, 3/4} -> {1/2}` with power-4 probes `1/128` vs `81/128`, an explicit finite model satisfies all three axioms simultaneously and consistently, while exhaustive enumeration over every candidate function proves zero solutions to the demanded "exact" selectors, purely by 2-to-1 pigeonhole non-injectivity. The augmented map `B(x) = (F(x), P_4(x))` is injective (trap T5).
- Universal 2-adic Lifting-the-Exponent theorem: for `F(x) = 2x mod 1` on `Q cap (0,1]`, the power probe `P_k(x) = F(x^k)` separates all rational fibers `{y/2, (y+1)/2}` if and only if `k >= 3`. `k = 2` has the unique rational collision `y = 1/2` (`P_2(1/4) = P_2(3/4) = 1/8`); for `k >= 3` the Rational Root Theorem plus 2-adic LTE valuations make `(n+d)^k - n^k = 2^(k-1) d^k` impossible (certified by exact root search for `k = 2..12` and the inequality `2^(2k-2) > 3k` for even `k = 4..40`).
- Boundary cases: `k = 3` reduces to `y^2 + y - 1 = 0`, obstructed over `Q` mod 2 and mod 3, with unique positive root `y = phi^-1 = (sqrt(5)-1)/2` in `Q(sqrt(5))`; `k = 4` carries the Gaussian norm `N_{Z[i]}((n+d) + ni)` and fails mod 5; the 3-adic extension `v_3(2^(2*3^n) - 1) = n + 1` with quotient `== 1 (mod 3)` is certified for `n = 0..8`.
- Real-field trap (T6): for every `k >= 2`, `g_k(0) = 1 - 2^(k-1) < 0 < 2^(k-1) - 1 = g_k(1)` forces a real irrational collision in `(0,1)` (exact brackets `k = 3`: `[618/1000, 619/1000]`, `k = 4`: `[693/1000, 694/1000]`), so probe separation is strictly a rational Diophantine phenomenon and fails over `R`.

## Pillar 4: Hexagonal Z[omega] D_6 bijection and exact Q(sqrt(2)) biphasic Allee threshold (C07–C08, T7–T8)

- Enumerating all 64 hexagonal 1-ring occupancy masks under `D_6` yields 13 orbits, and the map to `(L, G^2) = (|S|, N_{Z[omega]}(sum of unit vectors))` is an exact `13/13` bijection. Contiguous edge masks (`G^2 = 3, 4, 3` at `L = 2, 3, 4`) separate from all link/bridge masks (`G^2 in {0, 1}`) by an exact gap of at least 2.
- Obstructions (T7): on the square Moore 8-neighborhood, 51 `D_4`-orbits collapse to only 36 distinct `(L, G^2)` values; and two explicit finite hexagonal-lattice graphs (3 vertices vs 10 vertices) share the identical 1-ring `{(1,0), (-1,0)}` around the origin while having opposite articulation status, so local 1-ring sensing cannot determine global connectivity.
- Rational ODE stability over exact `Q(sqrt(2))`: the naive monotonic circuit `g(u) = 1/(1+u) - 1/2` has stable wild-type equilibrium `u* = 1` (`g'(1) = -1/4`) but sensing-loss mutant takeover `g(0) = +1/2`. The biphasic circuit `g(u) = 4u/(1+u)^2 - 1/2` has exact equilibria `u_+/- = 3 +/- 2 sqrt(2)` (stable/unstable) and unconditional mutant extinction `g(0) = -1/2`. In 2-type ratio control, other-signal loss already self-eliminates (`-1/2`) while own-signal loss takes over (`+1/2`) unless biphasic gating is applied (`-1/2`).
- Allee tradeoff (T8): achieving `g(0) < 0` forces an unstable Allee threshold `u_- = 3 - 2 sqrt(2)` with `1/6 < u_- < 1/5` exactly: `g(1/6) = -1/98 < 0` (collapse) vs `g(1/5) = +1/18 > 0` (recovery).

## Reproduction

```bash
cd studies/klein_coxeter_aes_2adic_hex_exact

# Generate results.json (identical to stdout of any run)
python3 -I -B verify_klein_coxeter_aes_2adic_hex.py > results.json

# Three-mode verification: isolated mode, optimized mode, warnings-as-errors
python3 -I -B verify_klein_coxeter_aes_2adic_hex.py
python3 -I -O -B verify_klein_coxeter_aes_2adic_hex.py
python3 -I -B -W error verify_klein_coxeter_aes_2adic_hex.py
```

Each run exits 0 with empty stderr, reports `8/8` checks passed and `8/8` traps passed, and exits 1 if any check or trap fails.

## Verification receipts

All three modes produced byte-identical stdout (SHA-256 over the full JSON report):

| Mode | Exit | stderr | stdout SHA-256 |
| --- | --- | --- | --- |
| `python3 -I -B` | 0 | empty | `4c48c166f8e68c2758b6e5649736088fa6235fb81021f29a8cb1c0047f3893b2` |
| `python3 -I -O -B` | 0 | empty | `4c48c166f8e68c2758b6e5649736088fa6235fb81021f29a8cb1c0047f3893b2` |
| `python3 -I -B -W error` | 0 | empty | `4c48c166f8e68c2758b6e5649736088fa6235fb81021f29a8cb1c0047f3893b2` |

`results.json` is byte-identical to that stdout (same SHA-256). Embedded payload digest: `payload_sha256_12 = 6f507becc238`. AST audit of the verifier: 0 bare `assert` statements, 0 float literals, 0 third-party imports (`fractions`, `hashlib`, `itertools`, `json`, `sys` only), 0 absolute host paths.
