# All-m CFI Zero-Counting Witness, Symbolic Robin-Kalman Commutation, Paley/Paulus Ramanujan Barbells, and B_59 S_5 Gross-Waldspurger Vanishing Twist

Exact rational study (pure Python stdlib `int`/`Fraction`: zero floats, zero int/int true division, zero bare asserts). One self-contained verifier, `verify_all_m_cfi_robin_kalman_paley_b59_gw.py`, runs 10 exact checks (C01..C10) and 8 adversarial negative traps (T01..T08), writes `results.json` next to itself, and exits non-zero on any failure.

## Pillar 1: Inductive all-m zero-counting (NOR, ;) formula family separating (m-2)-WL-blind CFI(K_m)

On every twin-free regular CFI(K_m) (compact form: m gadgets of 2^(m-2) even-parity states), define with k = m - 3 pebble deltas:

- `I = NOT(A ; NOT(A))` (exact identity relation),
- `D_C = AND_{r=1..k} (I & (A ; U_r ; A))` (diagonal projector onto the common neighborhood of the k-clique),
- `A_C = D_C ; A ; D_C` (induced adjacency on that common neighborhood),
- `Phi_m = A_C & (A_C ; A_C) & G_clique` (triangle inside the common neighborhood, gated on {u_1..u_k} being a k-clique).

This uses exactly m = tw(K_m) + 1 relational pebbles with **zero counting quantifiers**. Because CFI_b(K_m)[N(u)] is inductively CFI(K_{m-1}), any (m-3)-clique's common neighborhood reduces to K_3 + K_3 (untwisted, b = 0) versus C_6 (twisted, b = 1), so `Phi_m` outputs exact cardinality **12 vs 0**:

| m | vertices | pebbles | CFI_0 | CFI_1 |
|---|----------|---------|-------|-------|
| 4 | 16 | 4 | 12 | 0 |
| 5 | 40 | 5 | 12 | 0 |
| 6 | 96 | 6 | 12 | 0 |
| 7 | 224 | 7 | 12 | 0 |

On CFI(K_6) all **320/320 triangles from v = 0** are certified (induced common neighborhood is exactly K_3 + K_3 with 12 directed triangle edges vs 0), and the formula is permutation-invariant under pi(i) = (17i + 23) mod 96. **Tightness**: the full canonical (NOR, ;) + 2*Delta closure at k = 2 on 96-vertex CFI_0/CFI_1(K_6) produces identical atom counts and canonical tables across all 3 pair orbit types (adjacent 332 == 332, same-gadget 184 == 184, diff-gadget non-adjacent 332 == 332), certifying k = 3 (6 pebbles) is strictly tight against 4-WL blindness.

## Pillar 2: Symbolic Z[q] Kesten-McKay <-> AR(1) Robin-Kalman commutation and infinite Ramanujan barbell families

Exact Z[q] tridiagonal algebra proves, for all N >= 2,

`((q^2 - 1)/q) K_N(1/q)^{-1} = M_N(q) + ((q-1)^2/q) I_N`,

where M_N(q) is the Robin boundary Laplacian (Dirichlet tridiagonal with -1/q corner corrections) and K_N(1/q) the exponential AR(1) kernel. This implies `[M_N, K_N] = 0` and yields the O(1) closed inverse

`(G_N^(KM,u))^{-1} = (2/(q+1)) I + (2(q-1)^2/(q(q+1))) M_N(q)^{-1}`,

certified across all **78 (q, N) pairs** (q = 2..11, N = 2..14), extracting exact q_TT and Q_odd moments directly from the closed inverse with zero matrix inversion.

Block-lifting any conference graph H via `A(H) = [[J-I-H, H], [H, J-I-H]]` gives `S(H)^2 = mI - J`, exact spectrum `{m-1:1, 0:1, -1:m-1, +-sqrt(m):(m-1)/2}`, Sylvester-Hankel inertia (2, 0), and exact Ihara-Bass RH. Certified for the infinite **H = Paley(p)** family (p = 5, 13, 17, 29, 37; algebraic bound 3p >= 8 for all p >= 5) and all **15 Paulus SRG(25,12,5,6)** 50-vertex 24-regular barbells (max |lambda| = 5 < 2*sqrt(23) ~ 9.59). Negative control: the circulant q = 11 barbell (same 26v/12-reg size as Paley(13)) is disproved Ramanujan via exact rational Rayleigh quotient **-194/27** (ray^2 = 37636/729 > 44).

## Pillar 3: Higher-degree Gross-Waldspurger congruence laws and the first vanishing unsolvable S_5 twist

From-scratch Brandt matrices B_47 (S_4, h = 5) and B_59 (S_5, h = 6) are computed via quaternion ideal classes (no hardcoded matrices). For fundamental D < -4 every entry of the Gross lattice vector e_D is an even integer and gcd(W) = 1, forcing the Eichler congruence obstructions **23 | h(D)** on B_47 and **29 | h(D)** on B_59.

- Scanning all **594 inert fundamental discriminants -4000 < D < 0** on B_59,inf discovers the **unique vanishing twist D = -2231 = -23 * 97** (h(-2231) = 58 = 2 * 29, e_D = [12, 24, 24, 8, 24, 24] = 4W), an exact left Eisenstein eigenvector of B_59(ell) for all ell in {2, 3, 5, 7, 59}. By Gross-Waldspurger this implies central L-value vanishing across all 5 conjugates of the unsolvable S_5 quintic newform, i.e. analytic rank >= 2 per conjugate (>= 10 total on the fivefold J_0(59)^(-2231)).
- Scanning all **1,487 inert fundamental discriminants -10000 < D < 0** on B_47,inf proves **0/1487 vanish** (analytic rank 0 for all twists of the S_4 fourfold J_0(47); sharpest near-miss D = -3863, relative cusp ratio 7/22326).
- Twisted root numbers are even (eps = +1) for both B_47 and B_59 (Ogg primes, inert D), so vanishing is not parity-forced.

## Negative-control traps (all 8 must fire)

T01 k=2 blindness on CFI(K_6) (tightness); T02 non-clique triple and zeroed delta collapse Phi_6 to empty; T03 dropping the Robin boundary or the ((q-1)^2/q)I shift breaks [M, K] = 0 (unshifted off-diagonal -4/9); T04 circulant q=11 Rayleigh -194/27 exceeds 4q = 44; T05 wrong Ihara sign breaks the Eisenstein zero at u = 1 (det 0 vs 12); T06 D = -359 (h = 19, 29 ∤ 19) cannot vanish (cusp height^2 = 72/29); T07 the other 29 | h(D) discriminants (-2287, -2939, -3659) stay strictly nonzero (divisibility is necessary, not sufficient); T08 split D = -11 vanishes trivially with sum 0 != 2h = 2.

## Reproduction (3-mode parity)

All three modes must exit 0, produce 0 bytes on stderr, and byte-identical stdout:

```bash
python3 -I -B studies/all_m_cfi_robin_kalman_paley_b59_gw/verify_all_m_cfi_robin_kalman_paley_b59_gw.py
python3 -I -O -B studies/all_m_cfi_robin_kalman_paley_b59_gw/verify_all_m_cfi_robin_kalman_paley_b59_gw.py
python3 -I -B -W error studies/all_m_cfi_robin_kalman_paley_b59_gw/verify_all_m_cfi_robin_kalman_paley_b59_gw.py
```

Each run regenerates `results.json` (canonical JSON, sort_keys) beside the script; the payload SHA-256 prefix is printed on stdout. Runtime ~13 s on one core.
