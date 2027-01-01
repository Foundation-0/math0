# CLAIMS_SPEC.md: KP599 / Kneser-Poulsen (`1337isnot1337/solved-conjectures#599`)

This is the mathematical specification for the second verifier. Its hygiene check also reads both
verifier sources. The finite checks cover identities, exact ranks, inertia, signs and rational witnesses.
Recompute each one from the definitions given here, using `int` / `fractions.Fraction` only.
No floats, no `/` operator, no `assert`.

## Notation

* A configuration is a list of centers `p_1..p_N` in `Q^d`. Each ball has a squared radius `R_i = r_i^2 > 0`.
  Only squared radii enter. A primed configuration `p'` is the expanded one.
* `D_ij = |p_i - p_j|^2` and `D'_ij = |p'_i - p'_j|^2`. An expansion means `D'_ij >= D_ij` for all `i<j`.
* Power: `pow_i(x) = |x - p_i|^2 - R_i`. Ball `B_i = {pow_i <= 0}`.
* **Joint affine rank** of an index set `S`: `jrank(S) = rank[ (p_i, p'_i, 1) : i in S ] - 1`.
  Each row is in `Q^{2d+1}`. This is the affine dimension of `{(p_i, p'_i)}` in `Q^{2d}`.
* Centered Gram: `G = X^T X`, where the columns of `X` are `p_i - centroid`. Likewise `G'` from `p'`.
* Inertia `(n_+, n_-, n_0)` of a symmetric rational matrix.

---------------------------------------------------------------------------------------------------
## C1. Bezdek-Connelly interpolation (BC 2002, Lemma 1), exact form

Take a rational parameter `m` and put `c = (1-m^2)/(1+m^2)` and `s = 2m/(1+m^2)`, so that `c^2+s^2 = 1`.
Define `q_i = ( (p_i+p'_i)/2 + c (p_i-p'_i)/2 , s (p_i-p'_i)/2 )` in `Q^{2d}`. Then exactly

    |q_i - q_j|^2 = ((1+c)/2) D_ij + ((1-c)/2) D'_ij .

Check this for every pair of examples E1, E3, E4 at `m in {1/3, 1, 2, 5/7}`. Also check, at the same
`m`, that the affine rank of `{q_i}` equals `jrank(all)`. With `sigma = (1-c)/2` in `[0,1]` the squared
distances interpolate linearly, `D(sigma) = (1-sigma) D + sigma D'`.

## C2. Gram / joint-rank / inertia lemmas

For each of E1, E3, E3b, E4:

* (a) `rank G` equals the affine rank of `p`, and `rank G'` equals the affine rank of `p'`.
* (b) `rank(G + G') = jrank(all)`.
* (c) `n_+(G' - G) >= jrank(all) - rank G` and `n_-(G' - G) >= jrank(all) - rank G'`.
* (d) `G = -(1/2) J Dmat J`, where `J = I - (1/N) 11^T` and `Dmat` is the matrix of `D_ij`.

Expected values:
`E1: N=16, rank G=3, rank G'=3, jrank=6`;
`E3: N=7, jrank=6, inertia(G'-G)=(3,3,1)`;
`E3b: N=7, jrank=5, inertia(G'-G)=(2,2,3), rank(G'-G)=4`;
`E4: N=7, jrank=6`.

## C3. Endpoint calculus constants

* (a) Write unit-ball volumes as `omega_n = w_n * pi^{floor(n/2)}` with `w_n` rational, using
  `w_0=1`, `w_1=2`, and `omega_n = (2 pi / n) omega_{n-2}`. The sphere area is `sigma_{n-1} = n omega_n`.
  For `k = 1..10` check that `sigma_{2k-1}/2 = pi^k/(k-1)!`. That is, `k * w_{2k} = 1/(k-1)!`.
  This is the polar constant in `int_{R^{2k}} V(u - |z|^2) dz = (pi^k/(k-1)!) int_0^inf t^{k-1} V(u-t) dt`.
* (b) For `k = 1..6` and the test polynomial `V(v) = 3 - 2v + 5v^2 - v^3 + v^4/7`, the polynomial
  `I_k(u) = int_a^u (u-v)^{k-1} V(v) dv` with lower limit `a = -2` satisfies `d^k/du^k I_k = (k-1)! V(u)`.

## C4. Sign tables (the core of Theorems A and B)

Let `P(beta, j) = prod_{m=0}^{j-1} (beta - m)`, with `P(beta, 0) = 1`, and `beta = b/2`.

* (A) For `k = 1..12`, `b = 0..2k+6`:
  `b >= 2k-1  =>  P(b/2, k) > 0`;  `b = 2k-2  =>  P(b/2,k) = 0` and `P(b/2, k-1) = (k-1)! > 0`;
  `b = 2k-3` (with `k >= 2`)  =>  `P(b/2, k) < 0`.
* (B) For `k = 2..12`, `b = 0..2k+6`:
  `b >= 2k-3  =>  P(b/2, k-1) > 0`;  `b = 2k-4  =>  P(b/2, k-1) = 0` and `P(b/2, k-2) = (k-2)! > 0`;
  `b = 2k-5` (with `k >= 3`)  =>  `P(b/2, k-1) < 0`.

## C5. Radical-foot ownership polynomial and the triangle identity

Define

    Phi(Dij, Dil, Djl, Ri, Rj, Rl) = 2 Dij (Rl - Ri - Dil) - (Dij + Ri - Rj)(Djl - Dil - Dij).

* (a) Take the radical foot `f = p_i + lam (p_j - p_i)` with `lam = (Dij + Ri - Rj)/(2 Dij)`. Then
  `Phi = 2 Dij (pow_i(f) - pow_l(f))`, and `pow_i(f) = pow_j(f)`. Check on 40 pseudo-random integer
  configurations in `Z^3` with integer squared radii. The generator is fixed: `x_{n+1} = (1103515245 x_n + 12345) mod 2^31`,
  `x_0 = 2026`. Coordinates are `(x mod 19) - 9` and squared radii are `1 + (x mod 37)`, drawn in the
  order `p_i(3), p_j(3), p_l(3), Ri, Rj, Rl`. Skip draws where `Dij = 0`.
* (b) Swap symmetry: `Phi(a,b,c,Ri,Rj,Rl) = Phi(a,c,b,Rj,Ri,Rl)` as polynomials.
* (c) **Triangle identity** (polynomial identity in `a=Dij, b=Dil, c=Djl, Ri, Rj, Rl`):

      Phi(a,b,c,Ri,Rj,Rl) + Phi(c,a,b,Rj,Rl,Ri) + Phi(b,c,a,Rl,Ri,Rj) = -(2(ab+ac+bc) - a^2 - b^2 - c^2).

  The right side is `-CM`, where `CM = 16 Area^2`.
* (d) For noncollinear planar triples the coordinate λ_l of the in-plane radical center
  satisfies Φ_{ij|l} = −λ_l · CM. Use the next 30 planar draws (none collinear).
  The cyclic sum in (c) remains valid for collinear points.

Consequence used in the report: `Phi > 0` means ball `l` strictly power-owns the radical foot of `(i,j)`.
At most two of the three feet of a triangle can be owned in this sense.

## C6. E1 separates Theorem A from the count bound and the dimension test on the specified lift

d = 3, all `R_i = 1`. The centers (index order) are:

    cluster: (0,0,0),(1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,0,1),(0,1,1)
    arms:    (2,0,0),(3,0,0),(0,2,0),(0,3,0),(0,0,2),(0,0,3)
    movers:  (4,0,0),(0,4,0),(0,0,4)

The motion is `p'_i = 2 p_i` for indices 0..12, and for the movers
`p'_13 = (8, 1/2, 0)`, `p'_14 = (0, 8, 1/2)`, `p'_15 = (1/2, 0, 8)`.

Checks:

* (a) It is an expansion, and every pair is strictly changed (`D' > D`).
* (b) jrank(all) = 6 and N = 16 > d+3. BC Cor. 3 does not apply.
  BC Remark 1 applies via straight interpolation. For v_i=p'_i−p_i the minimum of
  (p_i−p_j)·(v_i−v_j) over all pairs is 1.
* (c) A pair is called possibly-intersecting unless it is certified disjoint. The certificate is
  `t = D - Ri - Rj > 0` and `t^2 > 4 Ri Rj`. For every possibly-intersecting pair `(i,j)`, let
  `Nhat_ij = {i,j} ∪ {k : neither (i,k) nor (j,k) is certified disjoint}`. Then `jrank(Nhat_ij) <= 5`.
  There are 45 such pairs, with maximum rank 3.
* (d) Gorbovickis' hypothesis fails. The pair `(0,1)` and the five other cluster balls all contain the
  point `(3/7,3/7,3/7)`, so 5 > d+1 = 4 other balls meet `B_0 ∩ B_1`.

## C7. Example E2 (influence sets defined from the wall disk are NOT monotone)

The configuration lies on the x-axis of `R^d`; the coordinate below is the first coordinate.
`i: x=0, R=4`. `j: x=1 -> 5/4, R=2`. `k: x=-1` (fixed). The radical foot of `(i,j)` is
`f = (d^2 + Ri - Rj)/(2d)`, where `d` is the coordinate of `j`.

* `f(0) = 3/2`, `f(1) = 57/40`, and the disk radius squared `Ri - f^2` is positive at both times.
  Expansion holds: `d_ij: 1 -> 5/4`, `d_ik: 1 -> 1`, `d_jk: 2 -> 9/4`.
* (I2, "halfspace cuts the wall") with `Rk = 198/25`: `pow_i(f) - pow_k(f) = Rk - 5 - 2f` is `-2/25 < 0`
  at time 0 and 7/100 > 0 at time 1 (the entire candidate disk is removed, leaving an empty wall).
* (I1, "ball touches the wall disk") with `Rk = 15129/2500`: `pow_k(f(0)) = 124/625 > 0` (does not touch)
  and `pow_k(f(1)) < 0` (touches).
* In both cases `B_i ∩ B_j ∩ B_k` is nonempty at time 0, with witness `x = 1`. This is consistent with
  Kirszbraun monotonicity of the triple-intersection influence set.

## C8. Example E3 (a monotone motion in R^3 exists, yet jrank = 6 > d+2)

`p = (2,0,0),(0,2,0),(0,0,2),(0,0,0),(1,0,0),(0,1,0),(0,0,1)`. Phases `a = 0,1,2` translate ball `a`
by `e_a` (unit coordinate vector). Before phase `a`, `<e_a, x_a - x_k> >= 0` holds for all `k != a`, in the current
configuration. So each phase is a straight-line motion in R^3 with all distances nondecreasing.
Final: `jrank = 6`. `E3b` is the result after phases 0 and 1 only.

## C9. Example E4 (local certificate for Theorem B's lower-bound-only condition)

d = 3, all `R = 2`. `i=(-1,0,0) -> (-6/5,0,0)`, `j=(1,0,0) -> (6/5,0,0)`. The other balls are
`l1=(0,1/5,0)`, `l2=(0,0,1/5)`, `l3=(1/5,1/5,0)`, `l4=(0,1/5,1/5)`, `l5=(1/5,0,1/5)`, with
`l' = (11/10) l + w` for
`w = (1/100,0,0), (0,1/100,0), (0,0,1/100), (1/100,-1/100,0), (0,0,0)`.

Checks:

* (a) It is an expansion on all 21 pairs, and `D'_ij > D_ij`.
* (b) The origin lies in all 7 balls, so all five `l` lie in `N_ij`.
* (c) `jrank = 6 > d+2`, so condition (a) of Theorem B fails. But `jrank <= d+4`.
* (d) For each `l`, `Phi_l(sigma) = Phi(D_ij(sigma), D_il(sigma), D_jl(sigma), R_i, R_j, R_l) > 0` on
  `[0,1]`, with `D(sigma) = (1-sigma)D + sigma D'`. The certificate for the quadratic
  `A sigma^2 + B sigma + C` is: `C > 0`, `A+B+C > 0`, and if `A > 0` and `0 < -B/(2A) < 1` then `4AC - B^2 > 0`.

## C10. Hygiene

The two verifier sources contain no float literal and no `float(` or `complex(` call. They contain no `/`
or `//` operator and no `assert`. They import nothing beyond `fractions`, `sys`, `ast`, `hashlib`.
