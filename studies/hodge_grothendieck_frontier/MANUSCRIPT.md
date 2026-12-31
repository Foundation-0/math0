# Hodge-Grothendieck Frontier: Unified Results Manuscript (clean public edition)

The three examples in this study ask what a coarse invariant can miss. Relative position can miss the signature of a Hodge form. A real cubic can pass local tests that an integral nef cone cannot satisfy. In an equiangular line system, averaging can erase a condition on a single sign matrix.

The bundle verifies exact witnesses and finite computations. The manuscript supplies proofs and identifies inputs from companion studies. The four-point SDP verdict at `(7,30,75)`, global determination of `Q_8^2`, and the existence of an Albert threefold with a smaller nef cone remain open.

## Source map and relation to preceding results

- Companion A: [Cubic norms, the Hodge index theorem and relative position](https://github.com/Foundation-0/math0/blob/a56f8f2c37e3de350450836a1ba0194efe8df92e/studies/hodge-motives-corpus-bridge/MANUSCRIPT.md), merged #531, Theorems 1, 4 and 5. V2.1 below restates the nef-arc obstruction already obtained in Theorem 4, Steps 4-5 and its closing scope paragraph; it is not a new geometric extension. The added material here includes exact checks of the stated arc and integral lattice conditions.
- Companion B: [Sharp full-vector Glennie bounds and a reusable F4 reduction](https://github.com/Foundation-0/math0/blob/323051c19e1fa3bce2f65d9a3a5390bc61948aab/studies/j3o-f4-reduction-g8-vector/MANUSCRIPT.md), merged #530, Theorems 2 and 4.
- Companion C: [Equiangular lines at cosine 1/7: the three-point optimum and a local parity bound](https://github.com/Foundation-0/math0/blob/81711211dc75327e9ce8eba89b2291479f3c5146/studies/equiangular-3pt-sdp-separation-d30/REPORT.md), merged #527, sections 5-6 and Theorem 3.
- No companion D is used by a stated result. The original working labels E and F have no identified public source in the supplied bundle. The finite extension and unit-corner examples are independently specified in [vector1_positivity.py](vector1_positivity.py) and [vector1_unitcorner.py](vector1_unitcorner.py); those artifacts are evidence for their stated concrete checks, not a source for general theorems or priority. The canonical-height example attributed to E is not included as established evidence. Claims attributed to an unidentified source are not asserted as independently verified here.
- [Lazic-Oguiso-Peternell, Proposition 2.2(ii)](https://arxiv.org/html/1601.01273v3) is the external semiampleness input: a nef Cartier divisor on a Calabi-Yau threefold which is not semiample has zero cube and zero second Chern pairing. It is used by contraposition, not certified by the finite verifier.

## Part 0 - Certified bedrock

Every result below peels to these bare typed operators, with no vocabulary smuggling:

1. Cubic norm form `N` on a 27-dimensional Jordan space `J_3(O)` with sharp product `X x Y = (X+Y)^# - X^# - Y^#`, trace `T`, determinant `det`, unit `E`, positive cone `Omega`, the connected component of `{det > 0}` containing the unit `E`. It consists of the elements with all Jordan eigenvalues positive.

2. Inverse Lefschetz operator `L_E^{-1}Z = T(Z,E)E/(2N(E)) - U_E Z/N(E)` and isotope Jordan product `X o_E Y` (classical; companion study A, Thm 1).

3. Glennie tensor `G_8(A,B,C)`, the degree-8 Jordan identity obstruction, with `Q_8 = <G_8,C>/3`.

4. Gram matrices `Gamma_2, Gamma_3` of traceless parts, with sharp bounds `|G_8|^2 <= det Gamma_2 (det Gamma_3)^2 / 2592` and `Q_8^2 <= (det Gamma_3)^3 / 23328` (companion study B, Thm 4).

5. Filtration pair `(F, F-bar)` with graded pieces, Weil operator `C_F`, Hermitian form `h_F(x,y) = S(C_F x, y-bar)`, and `Q_S = S(C.,.)`.

6. q-similitude `phi`: `S(phi x, phi y) = q S(x,y)`.

7. Biextension data: 3-step modulus `zeta = z/(ab)`, valuation `tau = max(0, -v_l(zeta))`, gauge group `Q_l^*`.

8. Moment matrices `Gram_2/Gram_4` of equiangular configurations; Seidel matrix `S` with `S + 7I >= 0` at cosine `1/7`.

9. Integral lattice data: `Lambda = J_3(O_int)` with `O_int` in `{Z^8, D_8*, E_8, D_8}`, cubic form `D^3 = kappa det`, linear form `c_2` in `Lambda^v`, nef cone `K`, and Riemann-Roch `chi(O_X(D)) = D^3/6 + c_2.D/12` integral.

10. Graded Frobenius-Lefschetz-Weil algebras `(A*, cup, L, S, Phi)` with axioms (B) Hard Lefschetz, (Hdg_1/Hdg_2) HR positivity, (C) enriched correspondence membership, (D) a perfect pairing on the declared algebraic classes, (W) Frobenius and purity, (Sp) specialness.

## Part 1 - Vector 1: positivity and extension invariants

### V1.T1 - PolPos criterion and exact witnesses

For a pure weight-one structure `(V, F, F-bar)` with an alternating rational form `S` satisfying `S(Jx,Jy) = S(x,y)`, one of `S,-S` polarizes the Hodge structure if and only if the Hermitian form `Q_S = S(C.,.)` is definite. The relative-position multiset `pos(F,F-bar)` is signature-blind: it is a function of the filtration pair alone, because it records only dimensions of graded intersections.

Derivation. Polarization of `+-S` means the Hermitian form `h_F` is positive definite on the `H^{1,0}` graded piece, which is exactly definiteness of `Q_S` on that piece; the converse direction is the same computation read backwards. Signature-blindness follows because `pos(F,F-bar)` is computed from intersection dimensions, which do not see the inertia of `Q_S`.

Exact witness W1 (over `Q^4`). `J = J_0 + J_0` with `J_0 = [[0,-1],[1,0]]`; `S_A = (1/2)(w + (-w))` from indefinite `h = diag(1,-1)`, `S_B = (1/2)(w + w)` from `h = I`. Same `J` gives same filtrations, hence identical `pos(F,F-bar) = {-1,-1,+1,+1}`, but the inertia of `Q_{S_A}` is (2,2) (unpolarized) while `Q_{S_B}` is (4,0) (polarized).

Weight-0 analogue on `Q^2`: `diag(1,-1)` vs `diag(1,1)`, both with pos `{0,0}`, inertias (1,1) vs (2,0). Hodge numbers and opposedness are computed over `Q(i)`; inertias, compatibility and alternation are re-derived over `Q`.

### V1.T2 - Trace and characteristic polynomial blindness

For `rho_c(n) = [[1,cn],[0,1]]` on `Q^2`, every matrix has trace 2 and characteristic polynomial `(x-1)^2`. The verifier computes the intertwiners of `rho_0` and `rho_1`, all of which are singular, and checks that `diag(2,1)` intertwines `rho_1` and `rho_2`. Thus these two scalar invariants miss the split versus nonsplit extension in this family.

V1.T1 gives a separate example of signature blindness. The unit-corner computation below gives an extension witness with the same image, fixed classes and traces.

### V1.T3 - Sharp spectral-purity bridge, one-directional (witnesses machine-verified)

Statement (forward). If `Q_S` is definite, `phi` is a q-similitude, and `phi C_F = C_F phi`, then every eigenvalue `lambda` of `phi` satisfies `|lambda|^2 = q`.

Derivation sketch. On each graded piece the form `h_F` is definite and `phi` is a q-similitude commuting with `C_F`; hence `phi` acts as a scaled isometry of a definite Hermitian form, which forces `|lambda|^2 = q` on every eigenvalue.

Both hypotheses are necessary and the converse is false, with exact witnesses:

- W3 (impure despite commuting): eigenvalues `{3,3,1/3,1/3}`, commutes with `J`, `q = 1`.

- W5 (impure despite definite PolPos): `diag(2,1/2,1,1)` on a polarized witness with definite `Q_S` and `q = 1`, but `phi' J != J phi'`; the `C_F`-commutation hypothesis is necessary.

- W6 (pure yet indefinite): the identity on an indefinite witness is pure; the converse fails.

- W4 (pure complex pair): charpoly `(x^2 - 6x/5 + 1)^2`, `|(3 +- 4i)/5|^2 = 1 = q`.

### V1.T4 - Strike 3: do cubic + inverse-Lefschetz numbers determine `Q_8^2`? (OPEN)

- The known 20-number collision pair of companion study A (Thm 5(b); 20 intersection numbers equal, `Q_8 = -4` vs `0`) is separated by inverse-Lefschetz and star products: exactly 12 of 84 dataset entries differ, with `-12` and `-8` at zero-based entry 22.

- At the exceptional triple and at a second tested point, `J_D` has rank 29 and its row space contains `dQ_8`. At `p_0` it has rank 28 and the added row `dQ_8` raises the rank to 29. Along the three tested coordinate directions, the slopes of `Q_8` are `4, 4, -4` and each dataset entry changes by `c_i t^2`.

- Exact symmetric collision pairs `dataset(p_0 + t e_j) = dataset(p_0 - t e_j)` (polynomial identity, all 84 entries) with `Q_8 = +-4t` distinct but `Q_8^2 = 16t^2` equal: sign-blindness is exact, and no automorphism of `J_3(O)` identifies the pair.

- For fixed `A,B` at `p_0`, each dataset argument is affine in `C`. Each entry of the dataset therefore has degree at most three in `C`. The two Glennie words have multidegree `(3,3,2)`, so `Q_8 = T(G_8,C)/3` also has degree at most three in `C`.

- On the span of the directions `e60,e70,e80`, exact comparison on the tensor grid `{-2,-1,1,2}^3` proves that the dataset is even and `Q_8` is odd under joint negation. The difference polynomials have degree at most three in each coordinate, so a vanishing tensor grid forces all their coefficients to vanish.

- Every symmetric pair in that span has equal `Q_8^2`. The companion search evaluates 278 distinct symmetric candidate pairs (v and -v give the same pair and are tested once; 340 candidates before deduplication) and reports every equal-dataset pair: all 278 tested pairs have equal datasets, and none has unequal squares. Global determination of the square remains open.

### V1.T5/T6 - Special-vs-exceptional obstruction theorem (witnesses machine-verified)

Statement. No Jordan algebra with `G_8 != 0` embeds into `End_sa(h(X))` under symmetrized composition `(fg+gf)/2`: the associative envelope forces Glennie's identity `G_8 = 0` (classical; companion study A, Thm 5(a)), so exceptional cubic intersection geometry (`J_3(O)`, Rost `g_3`) cannot lift to any associative correspondence representation.

Derivation sketch. Symmetrized composition lands in the associative envelope of the self-adjoint endomorphisms; Glennie's identity holds in every associative envelope, so any embedded Jordan algebra must satisfy `G_8 = 0`.

Exact invariants of the obstruction: `H_8 = (xyzyxzxy + yxzxyzyx)/2` exact in the free ring; `G_8 = 0` (Glennie) on `Sym_3(Q)` controls; witness triple `Q_8 = -4`, `T(G_8,C) = -12`, `|G_8|^2 = 72`, which equals `det Gamma_2 (det Gamma_3)^2 / 2592` exactly (extremal).

The bundle computes `|G_8|^2(p_0) = 24`. The normalized spin-1 maximum `8/81` is cited from companion study B, Thm 2. Homogeneity alone gives unbounded raw values by rescaling a triple where `G_8` is nonzero.

### V1 auxiliary - gauge-unit witness (machine-verified, 17 substantive checks)

Representations `rho_1` vs `rho_u` (`u` in `{2,6,3/7}`) share all 585 word-traces; the generated subgroups mod 25 are equal as sets (12,500 elements); `Fix` is equal at valuation level (126 diagonal exponent triples in `[-3,3]^3`); yet `dim Hom(rho_1,rho_1) = 1` vs `dim Hom(rho_1,rho_u) = 0` (exact nullspace over `Q`).

The closed image groups agree as well: for any 5-adic unit `u`, the closure of `<I + u E13>` is `I + Z_5 E13`, so the closed images agree and therefore so does `Fix(H)`. For these examples, the stated closed image, fixed sector and traces coincide, so any function only of those data agrees on them. The finite check is in [vector1_unitcorner.py](vector1_unitcorner.py); the original report F is not independently located.

`zeta_u = u zeta_1` holds by construction and is guard-checked under 20 random diagonal gauges. The companion counts 17 substantive checks; toolkit guards (q-integrality, matrix invertibility) and by-construction identities are fail-closed but uncounted.

## Part 2 - Vector 2: Albert CY3 beyond the full cone

### V2.T0 - Riemann-Roch congruence lock

Statement. On any integral Albert lattice `Lambda = J_3(O_int)` (`O_int` in `{Z^8, D_8*, E_8, D_8}`, all exactly FANO-closed, machine-verified) with `D^3 = kappa det`: RR integrality `chi = D^3/6 + c_2.D/12` in `Z` for all `D` forces `kappa = 0 (mod 6)` and `c_2` in `12 Lambda^v`.

For `B(X,Y)=N(X+Y)-N(X)-N(Y)`, the verifier computes `B(diag(1,1,0),diag(0,0,1))=1`. Additivity of `phi_kappa = 2 kappa N (mod 12)` then forces `2 kappa = 0 (mod 12)`. Conversely, if `kappa` is divisible by 6 and the norm is integral, `phi_kappa` vanishes. Riemann-Roch integrality is then equivalent to `c_2 in 12 Lambda^v`.

For other integral sublattices, apply the Chinese remainder theorem to 3 and 4. Additivity holds precisely when both of the following conditions hold.

- `kappa = 0 (mod 3)` or `N` is linear on `Lambda/3Lambda` modulo 3.
- `kappa = 0 (mod 2)` or `N` is linear on `Lambda/2Lambda` modulo 2.

The defect `B` is generally cubic in the two inputs, so values on pairs of basis elements alone do not establish additivity.

On all four full lattices `N` mod 2 and mod 3 are non-linear (machine-verified witnesses; on `J_3(D_8)`, `N = d_1 d_2 d_3 (mod 2)` exactly), so the admissible integers are `kappa in 6Z`. In the window `1 <= kappa <= 24`, they are `{6,12,18,24}`.

Sanity: rank-6 `J_3(Z)` reproduces the `E^3` model (`kappa = 6`, `c_2 = 0`).

Corrections on record: `E_8` is FANO-closed but non-unital (`1` not in `E_8`); the maximal unital closed lattice among those tested is `D_8*` (maximal among tested; no classification claimed); the det Re-term is `2Re((x_1 x_2) x_3)` and order matters (swapped order gives `N = -2` vs `+2`, falsified).

### V2.T2 - Rank and numerical dimension

Assume the cubic on `N^1(X)` is a nonzero multiple of the Albert norm under the chosen identification. Its polarization and the nondegenerate trace form identify the square of a divisor class with a nonzero scalar multiple of its adjoint `X^#`. The verifier computes trace Gram determinant `2^18` on `J_3(D_8*)`.

- For a nonzero nef class, rank one means `X^# = 0`, equivalently `D^2 = 0` and numerical dimension one. Rank two means `N(X) = 0` and `X^# != 0`, equivalently `D^3 = 0` and `D^2 != 0`. A semiample class of numerical dimension one gives a surface fibration over a curve. A semiample class of numerical dimension two gives a genus-one fibration.

- For a smooth K3 fibre `F = r g` with primitive integral class `g` on the fibre ray, adjunction gives `c_2.F = 24`, hence `c_2.g = 24/r`. For an abelian surface fibre, the pairing is zero.

- In the explicit three-dimensional slice with diagonal directions `D_1,D_2` and off-diagonal direction `w = slot_3(1)`, the verifier checks `X(a,m,b)^# = (ab-m^2)D_3` by polynomial interpolation. The nonzero points on that quadric have rank one. In particular `D_1 + m w + m^2 D_2` has rank one for all `m`.

- The pair `X_1 = D_1+D_2`, `X_2 = diag(1,1,0)+slot_3(1)` has determinant zero in both cases, with `X_1^# = D_3` and `X_2^# = 0`. The determinant therefore loses numerical dimension even in this slice.

### V2.T3 - The nef arc threshold (Theorem V2.1; restatement of #531, Theorem 4)

Let `X` be a smooth simply connected projective complex threefold with trivial canonical bundle and the Albert cubic as above. Let `f_1, w, q f_2` be three linearly independent classes in the Cartier divisor lattice `N^1(X)_Z`, with `q > 0` and `c_2(q f_2) > 0`.

The nef cone cannot contain rank-one classes `f(m) = f_1 + m w + m^2 q f_2` for infinitely many integers `m`. The assertion also applies to either sign of the linear term, by replacing `m` with `-m`.

For such integers of large absolute value, `c_2.f(m)` is positive and grows quadratically. A nef Cartier representative is semiample by Proposition 2.2(ii) of Lazic, Oguiso and Peternell, whose hypotheses hold here (choose two general very ample prime divisors with simple normal crossings). [Nef line bundles on Calabi-Yau threefolds, I](https://arxiv.org/abs/1601.01273v3)

By numerical dimension one, the morphism with connected fibres has a smooth general surface fibre with trivial canonical bundle. It is a K3 or an abelian surface. Positivity of `c_2.f(m)` forces the K3 case. Write `f(m) = k_m g_m` with `g_m` the primitive integral class on that ray. Then `c_2.f(m) <= 24 k_m`.

Let `M = Z f_1 + Z w + Z(q f_2)` and `I = [M_sat : M]` in the divisor lattice. The class `I g_m` belongs to `M`. The `f_1`-coordinate of `f(m)` is 1, so that of `I g_m` is `I/k_m`, an integer. Thus `k_m` divides `I` and `c_2.f(m) <= 24 I`, which contradicts the quadratic growth.

This is a conditional geometric obstruction with the stated lattice and nef hypotheses. The bundle verifies the polynomial identities for the displayed arc in the `D_1,w,D_2` slice.

### V2.T4 - The cubic stabilizers

The image of `Aut(X)` in `GL(N^1(X))` preserves the cubic and the covector `c_2`. In the Albert model it therefore lies in the stabilizer of `c_2` in the cubic-preserving group. A nonzero covector has a proper stabilizer because the dual 27-dimensional representation of the connected cubic group is irreducible.

The cubic-preserving Lie algebra has dimension 78. The Lie stabilizers at `E,D_1,D_1+D_2` have dimensions 52, 61, 52 and orbit dimensions 26, 17, 26. The unit stabilizer has Lie algebra `Der(J)` of type `F_4`. The rank-one and rank-two group types remain open here.

The computation checks 78 explicit independent kernel elements against all 3654 equations. The cubic infinitesimal action matrix has rank 651 modulo each of two primes. These lower bounds on rational rank give the matching upper bound on kernel dimension. Evaluation on the resulting rational basis gives the three stabilizer dimensions.

### V2 trace witness

Take `Lambda = J_3(D_8*)`, cubic `6 det`, covector `c_2 = 12 tr`, and cone `K = Omega-bar`. Riemann-Roch is integral by V2.T0. The spectral theorem gives nonnegative eigenvalues on `K`, so the trace is nonnegative there and vanishes only at zero. The unit Hessian has inertia `(1,26,0)`, checked over the rationals.

The arc `D_1 + m w + m^2 D_2` is the outer product of `(1,m,0)` with itself in the real symmetric slice. Its points lie in `K`, and the three arc coordinates are part of a lattice basis, so the points are primitive. The exact pairing `12(1+m^2)` reaches 24 at `m=1` and exceeds 24 for `|m| >= 2`. Hence these data satisfy the displayed local conditions but violate the conditional geometric bound.

## Part 3 - Vector 3: degree-2 HR and the standard-conjecture axiom laboratory

### V3.T3 - The finite algebra truth table

Every row declares `A_alg = A`. Condition (D) means zero radical for the intersection pairing on complementary degrees of this declared algebra. In this table it follows from Poincare duality.

Condition (C) tests membership of the lowering operator in the enriched correspondence algebra. Adjoining all degree-minus-one rank-one maps makes this automatic given (B) and Poincare duality. The cup operators, degree projections and pairing-adjoint of `L` alone have nonnegative degree. They cannot generate the nonzero lowering operator.

For a specified `q > 0` and `Phi`, (W) requires a graded unital algebra endomorphism with `Phi(L) = qL`, pairing similitude `q^d`, and `|lambda|^2 = q^{2k}` on `A^k`. All three maps in the table are pairing similitudes.

| Algebra | B | Hdg_0 | Hdg_1 | Hdg_2 | C (enriched) | D | W |
|---|---|---|---|---|---|---|---|
| GOOD, `(P^1)^4` | yes | yes | yes | yes | yes | yes | yes |
| W1, `Q[l,x]/(l^3+l x^2,x^3+2 l^2 x)`, `d=4` | yes | yes | yes | no | yes | yes | no |
| W2, hyperbolic, `d=2` | yes | yes | no | undefined | yes | yes | no |

W1 has `S(L^4)=3`, `Q_1(l-2x)=-12` and primitive `Q_2(3l^2+lx+2x^2)=-4`. Its chosen map fixes `A^1` and has eigenvalues `{2,4,8}` on `A^2`. The verifier detects failure of multiplication, scaling of `L`, and spectral purity in degrees 1, 2 and 3.

W2's chosen map satisfies the graded algebra and Lefschetz conditions, but its eigenvalues `{1,4,16}` on `A^1` fail purity at `q=4`. Each algebra also admits the pure multiplicative map that acts by `q^k` in degree `k`. The W column concerns the chosen map.

A separate counterexample concerns the restriction of the pairing. In GOOD set `n=h1*h2` and declare the unital graded subalgebra `Q[L,n]`. The ambient algebra satisfies (B) and all the Hodge conditions.

The subalgebra has degree-one part `Q L`, and its nonzero degree-three class `12 L n - L^3` pairs to zero with `L`, since `12 S(L^2 n)=24=S(L^4)`. Thus ambient (B) and `Hdg_all` do not imply (D) on every `L`-stable graded subalgebra.

The purity code checks rational roots and supported irreducible factors over `Q`. Squarefree reduction handles repeated factors, and exact quartic factorization handles products of distinct pure quadratics. The bundle runs a 19-case companion battery and an 18-case verifier battery.

### V3.T1/T2 - Degree-2 HR at `(a,d,n) = (7,30,75)`: data verified, verdict OPEN

- `det Gram` is switching-invariant (lemma below, machine-verified); exactly 3 isomorphism classes (8 labeled) of `4x4` Seidel matrices at `a = 7`, with `det Gram` in `{2048/2401, 2112/2401, 2160/2401}`, all positive, one value per class (all 64 Gram matrices positive definite).

- Derivation of the switching-invariance lemma: under a sign flip `S -> D S D` with `D = diag(+-1)`, the Gram matrix transforms as `Gram -> D Gram D`, so `det Gram -> det(D)^2 det Gram = det Gram`.

- Pair-disjointness eigenvalues on the primitive subspace: `{-(n-3), +1}` with multiplicities `n-1` and `C(n,2) - n` (confirmed `n = 4..7`; Johnson scheme `D = J - I - A_1`), indefinite; this is the shadow-mechanism witness (the max-symmetry average is indefinite at `n = 75`), not itself a wall.

- Cubic-diagonal formula, certified exhaustively: `(S^3)_{ii} = (n-1)(n-2) - 4 t_i` (`t_i` = number of negative triples through `i`), verified 64/64 (`n=4`), 1024/1024 (`n=5`), 1024/1024 classes (`n=6`).

  Derivation: `(S^3)_{ii} = 2 sum_{j<k, j,k != i} S_{ij} S_{jk} S_{ki}` (triangle products), a sum of `C(n-1,2)` signs `+-1`, so `(S^3)_{ii} = 2 T_i` with `T_i = C(n-1,2) (mod 2)`, giving the exact mod-4 congruence `(S^3)_{ii} = (n-1)(n-2) (mod 4)`; the `t_i` formula is its exact refinement. At `n = 75`: `(S^3)_{ii} = 5402 - 4 t_i = 2 (mod 4)`, mod-8 residue set by `t_i mod 2`.

  Cubic diagonals are switching-invariant (genuine two-graph data); at `n = 4` they index the 3 two-graph classes distinctly (`{-6}^4`, `{-2,-2,2,2}`, `{+6}^4`).

- For `n <= 7`, the symmetric matrix `7I+S` is strictly diagonally dominant since `7 > n-1`. It is therefore positive definite for every sign choice. The companion enumeration confirms this at `n=4,5,6` and records 3, 7 and 16 distinct determinants.

- Killing mechanism behind `74 < 75`, cited from companion report C, sections 5-6, Thm 3: exact enumeration of 32 candidate Seidel spectra (two independent enumerations agree; a global K test excludes 18); `Q = (S+7I)(S-9I)(S-11I)`, `M = 77I + 4S - S^2` satisfies `M = 3J (mod 4)` after switching to even negative valency at each vertex;

  mod-8 diagonal congruence via the `t_i` formula (common residue `3t mod 8`, where report C writes `t` for the row's negative-triple count `t_i`); residue-5 rows are killed by negative-trace bounds; the `t = 327` case (a row with negative-triple count 327) by rank-1 trace-17 parity;

  residue-1 rows are killed by the vertex-subset Rayleigh argument on `W = {i : Q_{ii} = 1}` (margins 630 at `k=0`, 318/5 at `k=1`). Coarse-blindness evidence: feasible all-degree 3-point moments exist with the SAME cubic trace.

  To reach that gauge at odd order, switch the vertices of odd negative valency. Their number is even, so this changes the parity precisely at those vertices. Then the count of sign disagreements off each pair of rows is even and every entry of `M` is 3 modulo 4. The spectrum enumeration and subset arguments are cited.

- Case I/II (does degree-2 HR / `Gram_4` collapse or separate at `n = 75`): OPEN. The full 4-point SDP verdict is out of scope for companion report C. Not overclaimed.

## Part 4 - The B1 shadow principle (cross-vector braid)

Statement (three falsifiable clauses; exhaustiveness honestly OPEN). Let `C` be a coarse relaxation (real or continuous positivity, sign-symmetrized averaging, finite local intersection numbers) and `F` a finer invariant that `C` quotients out. A wall is an object feasible for `C` yet infeasible in reality; the obstruction is a shadow of `F`:

- Clause 1a, congruence shadow: `F` is an integral congruence class (mod m) invisible to the real relaxation. Instances: the RR lock `kappa = 0 (mod 6)`, `c_2` in `12 Lambda^v`; Seidel mod-4 and mod-8 diagonal congruences via `t_i`.

- Clause 1b, identity-over-`Q` shadow: `F` is a polynomial identity over `Q` (not a congruence). Instances: Glennie `G_8` vs the 20 numbers; det-Gram switching-invariance.

- Clause 2, global geometric shadow: the obstruction comes from a global geometric or arithmetic invariant absent from the stated local or real tests. Non-vacuity: the clause must (i) name the invariant and (ii) exhibit a real/local-feasible violator.

  Instances: `c_2.g = 24/r` (K3 fibre `e = 24`; violator `gamma = tr` with `c_2.f(m) = 12(1+m^2)`). The canonical-height example in the original notes has no identified source and is excluded from the evidence.

- Clause 3, local-refinement shadow: the obstruction lives in a finer local invariant of the same object that coarser local data quotient out. Non-vacuity discipline (a)(b)(c): (a) name the coarser data and the finer invariant, where the coarser data is the certificate actually used; (b) exhibit an exact witness pair (coarser agree, finer differ); (c) state the provable no-go.

  Sub-types: identity (`G_8` vs 20 numbers), definiteness/signature (W1: identical pos, inertia (2,2) vs (4,0)), gauge-unit (the unit-corner pair `rho_1` vs `rho_u`), rank-refinement (the rank dictionary pair `X_1` vs `X_2`), plus Vector 3 instances (W1 algebra Hdg_1-holds/Hdg_2-fails; `Gram_4` 3-class placement vs the 3-point mean; disjointness spectrum on the primitive subspace).

The clauses are flavors, not mutually exclusive categories: det-Gram invariance is simultaneously 1b and clause-3, and the d=30 kill is 1a with 1b data jointly.

Placement table (ten supported examples and one unverified source lead; exhaustiveness OPEN):

| # | wall | clause | status |
|---|---|---|---|
| 1 | RR lock `kappa = 0 (mod 6)`, `c_2` in `12 Lambda^v` | 1a | machine-verified |
| 2 | Seidel mod-4/8 congruences behind `74 < 75` | 1a (+1b data jointly) | `t_i` formula certified exhaustively; killing mechanism precisely cited |
| 3 | `c_2.g = 24/r` (K3 fibre cap) | 2 | violator machine-verified |
| 4 | canonical heights | 2 | source E unidentified; not established evidence |
| 5 | Glennie `G_8` vs the 20 numbers | 1b / clause-3 identity | machine-verified |
| 6 | signature-blindness of `pos` | 3 (definiteness) | W1 machine-verified |
| 7 | unit-corner gauge blindness | 3 (gauge-unit) | 17 substantive checks |
| 8 | rank dictionary | 3 (rank-refinement) | witness pair plus no-go |
| 9 | W1 algebra: Hdg_1 holds, Hdg_2 fails | 3 (Vector 3 instance) | machine-verified |
| 10 | `Gram_4` class placement (3 det values by switching class) | 3 (Vector 3 instance) | machine-verified |
| 11 | pair-disjointness spectrum on the primitive subspace | 3 (Vector 3 instance) | machine-verified |

Exhaustiveness is OPEN with an honest tag: all ten supported examples place, but no proof exists that no fourth shape exists.

Refuted braid hypotheses (full ledger in Part 5): the B3 equivalence (definiteness iff Weil purity) is refuted (one-directional bridge; W5/W6); the B2 interaction claim (`Stab(c_2)` vs `G_8`) is refuted as an interaction claim (the axes are orthogonal: both combinations occur), though they reinforce each other in the Albert CY3 context.

## Part 5 - Falsified ledger (12 items; none may enter as verified)

1. B3 equivalence (definiteness iff Weil purity): converse false (W6); forward needs `phi C_F = C_F phi` (W5). The claim was formally retracted.

2. B2 interaction claim (`Stab(c_2)` forces or relates to `G_8 = 0`): orthogonal axes (both combinations occur).

3. Rank-2 Levi group type: dimension 52 verified, group type not established; retracted.

4. An earlier rank dictionary (rank-1 vs rank-2 fibration assignment inverted) was corrected in V2.T2.

5. `E_8`-unital claim and "\`D_8*\` the maximal unital closed lattice": `E_8` is non-unital; maximality downgraded to among-tested.

6. Naive basis-pair RR test: invalid (`B` is not bilinear); replaced by the `B = 1` diagonal witness plus the tensor/CRT criterion.

7. Pre-fix Weil-purity checker: false-flagged all non-real eigenvalue pairs; fixed, and verdicts re-derived unchanged.

8. Ambient `(B)` and `Hdg_all` forcing `(D)` on every `L`-stable graded subalgebra is refuted by `Q[L,h1*h2]` in GOOD.

9. "3 switching classes" terminology: corrected to 3 isomorphism classes / 8 labeled.

10. Sign typo in an early draft: `-2(t_1^2 + t_2^2 + t_3^2)` is negative-definite, not positive; repaired, math content unaffected.

11. Unqualified "`|G_8|^2` maximal at `p_0`": the normalized spin-1 maximum `8/81` is cited. Raw values are unbounded by rescaling.

12. Strike-3 sign blindness follows from the exact symmetric collisions through `p_0`. The finite search concerns unequal squares.

## Part 6 - Open problems (7 items, recorded as open inside this study)

1. OPEN 1, Case I/II: the definitive 4-point SDP verdict at `(a,d,n) = (7,30,75)` - does degree-2 HR (`Gram_4`) collapse or separate?

2. OPEN 2, strike-3 global: is `Q_8^2` determined by the cubic plus depth-1 inverse-Lefschetz dataset? A pair with equal datasets and unequal squares would refute determination. Symmetric pairs in the verified three-direction span have equal squares.

3. OPEN 3, smaller-nef-cone Albert CY3: existence or obstruction beyond the Thm V2.1 arc threshold; kill gate sharpened to `(D^3 = 6k det, c_2 = 12g != 0)`; first kill-gate candidate construction; sublattice RR locks.

4. B1 clause-system exhaustiveness: the ten supported examples place under {1a, 1b, 2, 3 + sub-types}; no proof that no fourth shape exists.

5. Rank-1 and rank-2 stabilizer Lie types (dimensions confirmed exact; group types not established beyond `Stab(1) = F_4`).

6. 27-dimensional Albert Sp witness (laboratory manifest open item).

7. Cited-not-rederived items: the companion report C 32-spectrum enumeration and section-6 subset arguments; the semiampleness input in V2.1; companion study B Thm 2; unidentified E/F reports (not independently cited evidence); minuscule `27'` irreducibility (classical); cone-conjecture inputs.

## Part 7 - Certification record

The verifier runs 41 checks in 23 groups with 5,691 items. An item is a mathematical comparison in a test body, which can compare a whole vector or matrix. Toolkit guards, subprocess output markers, checksum comparisons and prose pins contribute zero items.

The companion scripts run in each interpreter mode and their stdout digests are compared. The independent oracle re-derives 33 of 35 certificate values and value-checks the two stabilizer entries whose exact ranks come from the stabilizer companion.

Coverage limits: the 12 mathematical mutants touch 7 of the 22 non-prose groups and no companion script. The oracle covers no truth-table cell, Jacobian rank or restricted-pairing result, and `verify_vector3.py` builds its algebras from the verifier it cross-checks.

Companion scripts are linted for banned imports and inexact literals; true division on exact `Fraction` values is not statically banned, and no float leakage was found.

The mutation suite distinguishes math changes from prose changes and refusal tests. The sealing runner compares a fresh certificate to the on-disk bytes in check mode. The checksums and receipt record the sealed files and the per-mode output digests. Start with the [verification commands](README.md).
