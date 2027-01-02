# F4 Split-Cayley, PG(2,q) Conic+1 Non-Ramanujan Family, Jump #5, Frobenius-Schur Ribbon Theorem, and 5-Pin Tutte-Coxeter Q8-CFI

Exact rational verification study. Pure Python standard library (`int` / `Fraction` only): zero floats, zero complex arithmetic, zero bare asserts. The suite runs `10/10` exact checks and catches `12/12` adversarial traps, and produces a byte-identical `results.json` across three interpreter modes.

## Files

- `verify_f4_split_cayley_pg2q23_jump5_ribbon_arf_nonorient_5pin.py` - self-contained verifier (stdlib only).
- `results.json` - certified verifier output (10/10 checks, 12/12 traps, all pass).
- `DISCOVERY_MAP.md` - annotated map of every check and trap.
- `SHA256SUMS.txt` - SHA256 checksums for all files in this directory.

## Pillar A: 52D F4 Albert Algebra Split-Cayley and Optimal su(2) Block Depths

- 24 off-diagonal Albert derivations exactly preserve the Freudenthal determinant on the 26D `J_3(O)_0` and generate `dim(f_4) = 52`, certified modulo two primes.
- The short-root derivation obeys `D^5 + 5*D^3 + 4*D = 0`; monolithic Pade `[1/1]` and `[2/2]` approximants strictly escape `F_4`, while the degree-4 Pythagorean exponential `75*Q(D,1/2) = 75*I + 68*D + 32*D^2 + 8*D^3 + 2*D^4` preserves both `det(X)` and the Killing form identically, with exact inverse `Q(-1/2)`.
- Integer long-root `su(2)` triples in `{-1,0,+1}` satisfy `L^3 = -L`, and `18 = ceil(52/3)` conjugated blocks achieve exact full rank `52/52` with zero determinant and zero Killing-form error over `Q`. The same optimal minimal depth holds for `SU(3)` (3 blocks), `G_2` (5 blocks), `Spin(7)` (7 blocks), and `F_4` (18 blocks).

## Pillar B: Single-Secant PG(2,q) Theorem, Jump #5 g(30)=36, and Non-Automatic W(2,k)

- On `PG(2,19)` the `k=12` conic+2 arc has a strict best secant axis with `H = 59/6`. For every odd prime power `q >= 17`, the QR half-conic plus one axis point (`k = (q+3)/2`, off-conic `1`) is a complete arc with closed-form secant energy, giving an exact 1-vector Rayleigh bound that grows without bound while the floor bound stays near `9 + 4*sqrt(2)`. Thus `q = 17, 19` remain strictly Ramanujan, while `q = 23, 25, 29, 31` form the first infinite non-Ramanujan family with off-conic `1`.
- A lossless De Bruijn plus reversal cascade for `n = 10..30` proves `g(26..29) = [31,32,33,34]` and the exact Jump #5 value `g(30) = 36` (`V0 = 19`, `V1 = 17`), plus `g(31) = 37` and a witness `g(32) = 39`.
- A carry identity verified on `1..5000` proves an infinite 2-kernel, and exact full-range monochromatic-AP maxima on `[0,511]` separate six candidate colorings, with `beatty_sqrt2` maximal at `25`.

## Pillar C: Universal Frobenius-Schur Ribbon-Genus Theorem and First 4/5-Pin Q8-CFI Pairs

- Brute-force counts across 8 groups x 5 topologies (40/40 exact matches) confirm the orientable and non-orientable Mednykh ribbon-genus formulas with the Frobenius-Schur indicator computed directly from group squaring tables. Isospectral `Q_8` vs `D_4` tie on the sphere, torus, and Klein bottle yet flip sign on odd crosscap surfaces; the first zero-Arf 2-group `Q_8 o C_4` and `Heis_3` separate orientable surfaces yet collapse identically on all non-orientable ones.
- `Q_8`-CFI pairs built on the McGee graph (4-pin, 6-WL shadow) and the Tutte-Coxeter graph (5-pin, 7-WL shadow) unconditionally prove non-isomorphism via canonical gadget recovery and orientable Arf separation, with all `K_4`-minor brambles and gauge-push isomorphisms verified and `GF(2,3,5,7)` ranks blind.

## Reproduction

From this directory, run any of the three certified modes:

```
python3 -I -B verify_f4_split_cayley_pg2q23_jump5_ribbon_arf_nonorient_5pin.py
python3 -I -O -B verify_f4_split_cayley_pg2q23_jump5_ribbon_arf_nonorient_5pin.py
python3 -I -B -W error verify_f4_split_cayley_pg2q23_jump5_ribbon_arf_nonorient_5pin.py
```

Each run recomputes every check and trap from scratch, rewrites `results.json` next to the script, and prints the same payload to stdout. All three modes produce byte-identical `results.json` output.

## Certified SHA256

```
2572c2e35026a8ba8ec85c1279bb46b2a83ce90b7b4458ff96014dc08496e3fb  verify_f4_split_cayley_pg2q23_jump5_ribbon_arf_nonorient_5pin.py
37e3df0338b4eb09286f992443fc7c0410eab90eb8075c5dbeda3839a23713b2  results.json
68109343fc3776839300666c0900b9607a9542b0363ba2a66e526e8cf1b36b37  DISCOVERY_MAP.md
```

See `SHA256SUMS.txt` for the checksums of all four files, including this README.
