# SF-Basis Intensional Combinators x Pickett-Coleman CF x AES-256 Frobenius MITM x ReDAPT x Cantor Pairing x SFT

Pure-stdlib exact `int`/`Fraction` verification package (zero float literals, zero bare `assert` statements, no binary artifacts) crossing six pillars, staged under `studies/sfbasis_brouncker_cf_aes_frobenius_sft/`:

- `verify_sfbasis_cf_aes_sft.py` — standalone deterministic verifier (885 lines, ~0.2s, SHA-256 `dcd82bf3a0e23f8775693df182fcd53f8baad8f76fa3adf14fd717c71fcfd072`).
- `DISCOVERY_MAP.md` — full discovery map with per-pillar results, adversarial traps, and honest scope.

## Verified results (6/6 checks, 6/6 traps)

- **P1 SF-calculus intensional basis vs extensional `NOR`:** an independent exact SF-reducer certifies the unique 2-leaf single-combinator intensional basis `X2 = S*F` (generates `F` in 7 steps, direct `F`-factorization to `S` in 2), compact 3-leaf `X3 = F*(F*S)` (3/6 steps), exhaustive size-<=2 uniqueness (5/6 candidates fail on `PureS`/`PureF`/`OnlyFS` invariants), and live `F`-destructor separation of extensionally identical `SKS` (4 leaves) from `SKK` (5 leaves) — contrasting with the extensional Boolean `NOR` basis (all 16 binary ops, non-associative; cross-ref `math0#702`/`#704`).
- **P2 Pickett-Coleman CF == Wallis product == shifted Brouncker Stieltjes CF:** equivalence scaling `c_k = k` proves Pickett-Coleman identical to the exact Wallis product term-for-term (`n = 0..50`); shifting Brouncker's 1655 odd-square CF from `u=1` to `u = 4m+1` recovers Brouncker identically at `m=0` (`d=1..6`) and accelerates Pickett-Coleman at `N=50` (`m=25, u=101`) by `199x -> 9.03e5x -> 1.48e9x -> 1.23e12x -> 6.23e14x` (`d=0..4`), surpassing even Madhava `R_4(50)` by `23.3x` (Madhava itself beats raw Pickett-Coleman by `2.68e13x`).
- **P3 FIPS-197 AES-256 `H_17` Frobenius MITM:** pure-integer `F_{2^8}` real AES S-box (NIST anchors `0x00->0x63`, `0x53->0xed`, `0xff->0x16`) certifies `|H_17| = 17`, the `18 + 14*17 = 256` coset partition, Lemma 1 zero-error forward & inverse linearization (`k_si = -k mod 15`) across all 256 bytes, exact `F_2`-linearity of all 30 coset maps, live Depth-2 Eq.(19) tree splits with `0/256` errors over all `u_R`, `Sigma^4 = I` on all 16 vectors of `F_2^4`, and zero key-schedule S-boxes on `RK_2, RK_4, RK_6`.
- **P4 ReDAPT recurrent-depth phase transition:** exact Table 3 monotonicity inversion (OPD collapse vs SFT pass-inversion, `+823`/`+733` bps SFT+OPD gains at exact `2x` layer-eval cost for `4|L`); exact-`Q` `LoopRes` operator (`target = diag(8,27)`) reproduces both regimes — unadapted single-pass explodes (`0 -> 495940 -> 386612352`) while the SFT cube-root `diag(2,3)` converges (`612 -> 340 -> 0`).
- **P5 Cantor pairing, PMI & 3-gram blocker:** exact Cantor bijectivity on `[0..50]^2` (2,601 keys via pure `isqrt` unpair), zero-mean Map 3 PMI centering with `±0.85` clamp, exact 3-gram loop blocking — plus a live JS `binary64` collision: distinct pairs `(2^27, 0)` and `(2^27-1, 1)` map to adjacent integers above `2^53-1` that round to the identical IEEE-754 binary64 value (`BigInt` repair required).
- **P6 SFT Fold/Probe mod-5 separation & quotient non-factorization:** verifies `F(1/4)=F(3/4)=1/2`, `P(x)=F(x^4)` yielding `1/128 < 1/2 < 81/128`, `200/200` reduced rationals (`d <= 25`) separated, and the exhaustive `F_5^2` check confirming `(2n+d)((n+d)^2+n^2) == 8d^3 (mod 5)` has unique solution `(0,0)`. Logical audit: `propext`, `Quot.sound`, `Classical.choice` are 100% consistent in the finite canonical model — the genuine core is quotient non-factorization (`neg exists f, f o F = T` when `F(a)=F(b)` and `T(a)!=T(b)`), the exact same intensional-vs-extensional separation theorem as P1. Unifying collision: single-squaring `F(x^2)` collides at the exact witness pair (`F(1/16) == F(9/16) == 1/8`), explaining why the probe must square twice.
- **Traps T1-T6 (all caught):** `F*S` preserves `OnlyFS` and extensional evaluation cannot split `SKS`/`SKK`; wrong-sign Brouncker tail degrades accuracy `>1000x`; wrong AES coset breaks linearization and odd-weight key diffs break `Sigma`-cancellation; unadapted 3-pass error explodes (`>10^6`) while SFT 1-pass stays high (`612`); live binary64 Cantor collision and 4-gram loop delay; single-square `F(x^2)` collides at `1/8`.

## Verification

```
python3 -I -B verify_sfbasis_cf_aes_sft.py
python3 -I -O -B verify_sfbasis_cf_aes_sft.py
python3 -I -B -W error verify_sfbasis_cf_aes_sft.py
```

All three modes exit 0 with empty stderr and byte-identical stdout SHA-256 `46cf0b1f5c6e3ae138711be5669eedb1f7260a3d811dd2d25e44b45629d7730c` (payload SHA-256-12 `fa2d461dc8e3`). 6/6 checks pass, 6/6 traps caught, 0 bare `assert` statements and 0 float literals / `float()` calls (AST-verified).

## Scope and attribution

The 14-round AES-256 single-key bound (`2^251.5`-`2^252.5`) relies on `D=2^112` chosen plaintexts and `M=2^237` blocks under unit-RAM S-box equivalence — not a practical break, though the Lemma 1 / Theorem 2 / `Sigma^4=I` algebra is 100% exact. Sources: `sigilante/lean-ski` (`Ski/SFBasis.lean`, SF-calculus intensional basis); Pickett & Coleman, *AMM* Dec 2008 (harmonic-diagonal continued fraction for pi); Wei, Wei, Zhang, Cheng, *Multi-Depth Frobenius Meet-in-the-Middle Cryptanalysis* (AES-192/256, Lemma 1, Theorems 1-3, Eq. 19); *ReDAPT: Recurrent Depth Adaptation for Large Reasoning Models* Sec. 3.1/5.1 Table 3; `CosmicScholar/Kestrel` (JS `cantorPair`, PMI steering, 3-gram blocker); Zenodo 25639992 (Fold/Probe mod-5 separation claims). Cross-refs: `math0#702`, `math0#704`.
