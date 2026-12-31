# Rational polynomial irreps of Spin(3), parity-odd invariants of point clouds, and F2 homology of surface and colour codes

## 0. Scope, conventions and status

Three independent exact studies are collected here. All computations use integers and fractions only. A number written in the form `key = value` is a verified fact: the verifier recomputes it and compares it with this text. Appendix A lists all of them. The overview table below, the statements of Theorems 1 to 15 and the formula lines that restate them are compared with templates whose central constants and exponents are filled in from the same computation. The remaining prose, proofs included, is only protected against unnoticed change, by a digest for each section. That protection says nothing about its truth: the proofs for all degrees, all clouds and all discs have to be judged by a mathematical reader.

Novelty tags. `N0`: known, or an immediate consequence of textbook facts. `N1_prov`: a sharpening, an explicit form or a combination for which a short literature search found no source. `N2_prov`: a new theorem of independent weight. **No item is tagged `N2_prov`.** The search was brief, nothing has been refereed, and a provisional tag is not a claim of priority.

Background for the `N0` items: Wigner matrices as polynomials in quaternions [B]; triple products of multipoles and their parity [HKL], [K], [PMOLK], [HDPD]; surface and colour codes as chain complexes [DKLP], [BM]; projection and unfolding of colour codes [D], [KYP].

| Item | Statement | Tag |
|---|---|---|
| Theorem 1 | Integral polynomial form of D^l on R^4, degree 2l, and sharpness of the degree | `N0` |
| Theorem 2 | For every l the matrices D^l(q) have a form with entries in Q[w,x,y,z] that is orthogonal up to the factor \|q\|^(4l) | `N1_prov` |
| Theorem 3 | Frame identity and uniform Jacobian identity with the constant 4l(2l+1) | `N1_prov` |
| Theorem 4 | Exact order of the chart singularity; rational charts and series that avoid it | `N0` |
| Theorem 5 | Coupling matrices: exact equivariance on R^4 | `N0` |
| Theorem 5(c) | The norm of a coupling matrix modulo squares is an invariant; table for l <= 4 | `N1_prov` |
| Theorem 6 | Parity rule and the obstruction for O(3) averages | `N0` |
| Theorem 7 | Odd triple contractions with a repeated degree vanish on one channel and on one shell; first distinct odd triple (2,3,4) | `N0` (the triple is in [PMOLK] and [HKL]), shell form `N1_prov` |
| Theorem 8, mechanisms | The contraction (2,3,4) on generically 4 points with the factor abc V, (3,4,6) on generically 12 points, and (2,2,3) with two different second-rank tensors | `N0` [HKL] |
| Theorem 8, ladder | One ladder T1 to T5 with exact integer values and rational normalisations, and the corrected 12 point factor U - 3P in place of U - 4P | `N1_prov` |
| Theorem 9 | Order against band limit for the disphenoid | `N1_prov` |
| Theorem 10 | Least degree of a nonzero permutation invariant pseudoscalar: 7 with a fixed origin, 9 with translation invariance | `N1_prov` |
| Theorem 11 | No finite band limit detects all chiral clusters | `N1_prov` |
| Theorem 12 | Homological equivalence with two-sided certificates | `N0` |
| Theorem 13 | For a triangulated disc with triangular boundary and proper three-colouring, restriction induces an isomorphism on homology | `N0` for the chain map [D], `N1_prov` for the triangular case with boundary |
| Theorem 14 | Exact sequences coupling two or three restricted codes | `N1_prov` |
| Theorem 15 | The restriction does not preserve distance: nontrivial cycles of weight 1 | `N1_prov` |

Conventions. q = (w,x,y,z) is a real quaternion, |q|^2 = w^2+x^2+y^2+z^2. The matrix R(q) is the homogeneous Euler-Rodrigues matrix with first row (w^2+x^2-y^2-z^2, 2(xy-wz), 2(xz+wy)); for |q| = 1 it is the rotation X -> q X q^(-1). H_l is the space of harmonic homogeneous polynomials of degree l on R^3, of dimension 2l+1. The Fischer product is <f,g> = f(d/dX) g.

# Part I. Polynomial irreps on R^4

## 1. The integral polynomial lift

The identities R(pq) = R(p)R(q) and R(q)^T R(q) = |q|^4 I hold as polynomial identities. For f in H_l put (D^l(q) f)(X) = f(R(q)^T X).

**Theorem 1.** (a) In a Z-basis of the lattice H_l(Z) of harmonic polynomials with integer coefficients, D^l(q) has entries in Z[w,x,y,z], homogeneous of degree 2l and even in q. Hence D^l and all its derivatives are polynomials on R^4, with no denominator and no root. (b) D^l(pq) = D^l(p) D^l(q). (c) Under the parametrisation n(u,v) = (u^2-v^2, i(u^2+v^2), -2uv) of the null cone, D^l becomes the action of SU(2) on Sym^(2l)(C^2). (d) Every entry of D^l is harmonic on R^4. No polynomial of degree below 2l agrees on S^3 with a nonzero entry.

*Proof.* If A A^T = s I then the Laplacian satisfies Lap(f o A) = s (Lap f) o A, so D^l(q) maps H_l to itself. R(q) has integer coefficients of degree 2, so f o R(q)^T has coefficients in Z[w,x,y,z] of degree 2l. H_l(Z) is the kernel of an integer matrix, hence a direct summand of the lattice of all integer polynomials, and there is an integer left inverse L of the basis matrix K. So D^l = L Sym^l(R^T) K is integral. This is (a), and (b) follows from R(pq) = R(p)R(q). For (c), n(u,v).n(u,v) = 0 and R(q)^T n(u,v) = n(u',v') with u' = (w+iz)u + (y+ix)v and v' = (-y+ix)u + (w-iz)v. A harmonic polynomial is determined by its values on the null cone, so f -> f o n is an equivariant isomorphism from H_l onto the forms of degree 2l. For (d), put a = w+iz and b = y+ix. The entries on Sym^(2l) are coefficients of (s(au+bv) + t(-b'u+a'v))^(2l), where a', b' are the conjugates. The Laplacian of R^4 is 4(d_a d_a' + d_b d_b'). On a power of a linear form it gives the factor (su)(tv) + (sv)(-tu) = 0. If a polynomial of degree below 2l agreed on S^3 with a nonzero harmonic h of degree 2l, then h would be orthogonal on S^3 to itself, because restrictions of polynomials of lower degree are sums of spherical harmonics of degree below 2l. This is impossible. QED

Both constructions, by substitution of R(q)^T and by Sym^(2l), were carried out symbolically for l <= 4 and agree entry by entry. The integral matrix for l = 4 has `P1.integral_terms.l4 = 2883` terms in total. The homomorphism property was checked symbolically in eight variables for R and at the `P1.hurwitz_units = 24` Hurwitz units and further rational points for all l <= 4.

*Remark.* D^l is even in q, and 4qq^T is linear in the entries of R(q) and |q|^2. So D^l is also a polynomial of degree l in the entries of R. The representation is smooth on SO(3) itself; the lift to S^3 is convenient but it is not what removes the singularity. The singularity belongs to the angle chart only (Section 3).

## 2. A rational orthogonal form for every l

In the usual orthonormal real harmonics, D^l contains square roots for l >= 2. They can be removed for every l.

**Theorem 2.** For every l >= 0 there is a basis of H_l(Q) in which all vectors have the same Fischer norm and are pairwise orthogonal. In such a basis D^l(q) has entries in Q[w,x,y,z], and D^l(q)^T D^l(q) = |q|^(4l) I.

*Proof.* Let h_m = (x+iy)^m P_m(z, x^2+y^2), 0 <= m <= l, be the weight vectors with rational coefficients, and N_m the Fischer norm of Re h_m, which equals that of Im h_m for m >= 1. On the null cone x+iy = -2v^2, z = -2uv and x^2+y^2 = -4u^2v^2, so h_m o n is a nonzero rational multiple c_m of u^(l-m) v^(l+m). The invariant Hermitian norm of this monomial is (l+m)!(l-m)! up to a common factor, and invariant forms are unique up to scale. Hence, modulo squares of rationals,

  N_m / N_0 = 2 (l+m)! (l-m)!  for m >= 1.

After division by N_0 the Fischer form is 1 + sum b_m |z_m|^2 with b_m = 2(l+m)!(l-m)! and z_m in Q(i). Consider the Hermitian form diag(b_1,...,b_l) over Q(i). A positive definite quaternary quadratic form over Q represents every positive rational: over each Q_p a nondegenerate quaternary form represents every nonzero element, and the theorem of Hasse and Minkowski applies [S]. So diag(b,b') represents 1, and comparing determinants diag(b,b') is isometric to diag(1,bb'). By induction the form is isometric to diag(1,...,1,B) with B the product of the b_m. Finally

  B = 2^l prod_(m=1..l) (l+m)!(l-m)! = (2^l prod_(k=1..l) (2k-1)!)^2,

because prod_(j=0..2l) j! = 2^l l! prod_k ((2k-1)!)^2. So B is a square and the form is isometric to the sum of 2l+1 squares. The transition matrix gives the basis. The Fischer product satisfies <f o A, g o A> = s^l <f,g> when A A^T = s I. With s = |q|^4 this gives the orthogonality relation. QED

The weight basis alone does not suffice, even after rescaling its vectors: the classes of b_m modulo squares are `P1.weight_classes.l1 = 1`, `P1.weight_classes.l2 = 3,3`, `P1.weight_classes.l3 = 6,15,10`, `P1.weight_classes.l4 = 10,5,70,35`, and 3 is not a sum of two rational squares. Weights must be mixed: 1 with 2 for l = 2 and l = 3, and 3 with 4 for l = 4. Explicit bases for l <= 4 are in the certificate. The least common denominators of D^l in them are `P1.orthonormal_den.l1 = 1`, `P1.orthonormal_den.l2 = 3`, `P1.orthonormal_den.l3 = 75`, `P1.orthonormal_den.l4 = 35`. These denominators are constants, never functions of q, and they depend on the chosen basis. The orthogonality relation was verified as an identity of polynomials for l <= 4.

**Theorem 3.** Let e_0 = 1 and e_1, e_2, e_3 = i, j, k, and let J_a be the matrix of f -> -((e_a x X).grad) f. Then

(a) the derivative of D^l at q = 1 is 2l I in the direction e_0 and 2J_a in the direction e_a, with [J_1,J_2] = J_3 cyclically and J_1^2+J_2^2+J_3^2 = -l(l+1) I;

(b) for every q and every a, sum_mu (q e_a)_mu dD^l/dq_mu = D^l(q) dD^l(1)[e_a];

(c) in a basis as in Theorem 2, sum_mu (dD^l/dq_mu)^T (dD^l/dq_mu) = 4l(2l+1) |q|^(4l-2) I for l >= 1.

*Proof.* (b) is the derivative of D^l(q(1+t e_a)) = D^l(q) D^l(1+t e_a) at t = 0. In (a), the direction e_0 is Euler's relation, and 1+t e_a is a rotation by the angle 2t about e_a to first order. For (c), the vectors q e_a / |q| form an orthonormal frame of R^4. So the left side is |q|^(-2) sum_a (dD(1)[e_a])^T D^T D dD(1)[e_a] = |q|^(4l-2) (4l^2 - 4 sum J_a^2), since the J_a are antisymmetric. This equals |q|^(4l-2) (4l^2 + 4l(l+1)) I. QED

On S^3 the Jacobian therefore has the same size at every point, including the identity. The constants are `P1.jacobian_square.l1 = 12`, `P1.jacobian_square.l2 = 40`, `P1.jacobian_square.l3 = 84`, `P1.jacobian_square.l4 = 144`. For l = 0 the representation is trivial and its derivative is zero, `P1.jacobian_square.l0 = 0`; the derivative at the identity is nonzero exactly for l >= 1.

## 3. What is singular at R = I, and what is not

Write t = tr R and let theta in [0, pi] be the rotation angle, t = 1 + 2 cos(theta).

**Theorem 4.** (a) (d theta/dt)^2 = 1/((3-t)(1+t)). In the parameter s = tan(theta/2) this is (1+s^2)^2/(16 s^2), with a pole of order `P1.pole_order_squared = 2`. So d theta/dt has a pole of order exactly one in s, that is, it grows like (1/2)(3-t)^(-1/2). (b) The derivative of the axis k/|k| with respect to the Rodrigues vector k = tan(theta/2) n is (I - n n^T)/|k|, again a pole of order one; and theta itself is not differentiable at R = I: along the line k = h n its one-sided derivatives at h = 0 are `P1.angle_slopes = 2,-2`. (c) The composite cos(theta(t)) has derivative (2 sin(theta))/(4 sin(theta)), which is formally 0/0 at R = I and has the constant value `P1.composite_limit = 1/2`. (d) With u = (3-t)/4 = sin^2(theta/2),

  log R = (1/2) f(u) (R - R^T),  f(u) = sum_n a_n u^n,  a_n = 4^n (n!)^2/(2n+1)!,

for theta < pi. Here f is the power series solution of 2u(1-u) f' + (1-2u) f = 1, with coefficients `P1.taylor = 1,2/3,8/15,16/35,128/315` and so on, and for 0 <= u < 1 the error after the term N lies between 0 and a_(N+1) u^(N+1)/(1-u). (e) The Cayley chart k = vee(R - R^T)/(1 + tr R) is a rational map, regular for all theta < pi, with derivative vee(A - A^T)/4 at R = I in the direction A.

*Proof.* (a) t = (3-s^2)/(1+s^2), so (3-t)(1+t)(1+s^2)^2 = 16 s^2, and this is 4 sin^2(theta) times (1+s^2)^2. (b) Differentiate n|k| = k. Along k = h n_0 the angle is 2 arctan|h|, with derivative 2/(1+h^2) for h > 0 and -2/(1+h^2) for h < 0, so the one-sided slopes at h = 0 are 2 and -2. (c) is the chain rule. (d) If g(x) = arcsin(x)/sqrt(1-x^2) then (1-x^2) g' = 1 + x g. Put g = x f(x^2). The recursion is (2n+1) a_n = 2n a_(n-1), so the a_n decrease, which gives the error bound. Since theta/sin(theta) = f(sin^2(theta/2)) and R - R^T = 2 sin(theta) [n], the formula for log R follows. (e) tr R(q) + |q|^2 = 4w^2 and vee(R - R^T) = 4w(x,y,z), so k = (x,y,z)/w. QED

The differential of the logarithm follows from (d): in the direction A it is (1/2) f(u)(A - A^T) - (1/8) f'(u) tr(A) (R - R^T). At R = I it is (A - A^T)/2. Low-order rational replacements for f are the Pade approximants with numerators and denominators (coefficients of 1, u, u^2)

* order [1/1]: `P1.pade1_p = 1,-2/15`, `P1.pade1_q = 1,-4/5`, with q f - p = `P1.pade1_error = 16/525` u^3 + ...;
* order [2/2]: `P1.pade2_p = 1,-2/3,8/315`, `P1.pade2_q = 1,-4/3,8/21`, with q f - p = `P1.pade2_error = 128/72765` u^5 + ....

Both denominators q are positive for 0 <= u <= 3/4, that is for angles up to 2 pi/3. Indeed q' is affine in u and negative at both ends of the interval, so q decreases and its least value is q(3/4), which is `P1.pade1_least_denominator = 2/5` and `P1.pade2_least_denominator = 3/14`.

*Which part is removable.* Only composites such as cos(theta(R)), theta^2, log R or D^l(R) extend smoothly to R = I. The angle and the axis do not: their singularity is genuine. Differentiation of a formula through the angle fails at R = I because it multiplies a pole by a zero, although the composite is a polynomial. All maps in (d) and (e) still fail at theta = pi, as they must, since SO(3) has no global chart. The four numbers 1 + tr R and 1 + 2R_ii - tr R are 4w^2, 4x^2, 4y^2, 4z^2 and add up to 4, so at least one is >= 1 and four such charts cover SO(3).

## 4. Coupling matrices

**Theorem 5.** Let |l1-l2| <= L <= l1+l2 and k = l1+l2-L. (a) The k-th transvectant of binary forms, divided by i^k, gives a rational matrix C from V_(l1) tensor V_(l2) to V_L in the bases of Theorem 2, unique up to a rational factor. (b) As an identity of polynomials on R^4,

  C (D^(l1)(q) tensor D^(l2)(q)) = |q|^(2k) D^L(q) C.

On S^3 the factor is 1. (c) C C^T = c I with c a positive rational. The class of c modulo squares depends only on (l1,l2,L), not on the bases. The normalised coupling matrix can be chosen rational if and only if this class is 1.

*Proof.* A transvectant of order k is equivariant under GL(2) with the factor det^k, and here det = |q|^2. Complex conjugation on forms corresponds to the real structure of H_l and multiplies the transvectant by (-1)^k. This gives rationality after division by i^k. Uniqueness is Schur's lemma together with multiplicity one, and so is C C^T = c I. A second choice of bases as in Theorem 2 differs from the first by T with T^T T = r I. Since the dimension 2l+1 is odd, det(T)^2 = r^(2l+1) shows that r is a square, so T is an orthogonal matrix times a rational number and c changes by a square only. QED

All 65 triples with l1, l2, L <= 4 were built and checked: C C^T = c I, infinitesimal equivariance with the generators J_a (which implies (b) on S^3 because S^3 is connected), and (b) itself at rational and Hurwitz points. The transvectant coefficients were compared with the signed squares of the Racah formula in `P1.racah_entries = 1439` entries.

Exactly `P1.cg_rational_isometries = 12` of the `P1.cg_count = 65` triples have class 1, that is, 12/65 of the couplings have a rational normalised form and the other `P1.cg_irrational_isometries = 53` do not. Examples of the class: `P1.cg_class.1,1,1 = 2`, `P1.cg_class.1,1,2 = 6`, `P1.cg_class.2,2,3 = 10`.

# Part II. Parity-odd invariants of point clouds

## 5. Parity and repeated degrees

A cloud is a finite set X of points in R^3. Its multipoles are the binary forms M_(a,l)(X) = sum_i |x_i|^(2a) (x_i.n(u,v))^l, of type V_l, where a is the radial channel. I_(l1 l2 l3) denotes the contraction by transvectants of three multipoles. It is a real number for even l1+l2+l3 and i times a real number for odd l1+l2+l3; we record the real number. X is *chiral* if no improper isometry maps X to itself.

**Theorem 6.** M_(a,l)(-X) = (-1)^l M_(a,l)(X). Hence a contraction of multipoles with odd degree sum is invariant under SO(3) and changes sign under X -> -X, while all functions of the distances and all contractions with even degree sum agree on X and -X. The average over O(3) of a function that is odd under -I and invariant under SO(3) is zero. For an SO(3)-invariant polynomial homogeneous of degree D in the coordinates, the sign under X -> -X is (-1)^D. A cloud is chiral if and only if some SO(3)-invariant polynomial, symmetric in the points and homogeneous of odd degree (hence odd under inversion), is nonzero on the cloud centred at its centroid.

*Proof.* Only the last statement needs an argument. Orbits of a compact group are separated by invariant polynomials. If X is chiral then X and -X lie in different orbits of SO(3) x S_n, so some invariant p has p(X) different from p(-X). The odd part of p is then nonzero on X, and so is one of its homogeneous components, which has odd degree. Conversely, a polynomial that is homogeneous of odd degree changes sign under inversion and is invariant under rotations and permutations, so it vanishes on every achiral cloud. Homogeneity matters here: a polynomial of odd total degree that is not homogeneous may contain a constant term, and then it can be nonzero on achiral clouds. QED

The polarised kernels, evaluated on single points x, y, z with d = det[x,y,z], are

* I_111 = c d, `P2.kernel.111 = 32`;
* I_122 = c d (y.z), `P2.kernel.122 = -18432`;
* I_223 = c d (5(x.z)(y.z) - (x.y)|z|^2), `P2.kernel.223 = 13271040`;
* I_234 = c d (7(x.z)(y.z)^2 - 2(x.y)(y.z)|z|^2 - (x.z)|y|^2|z|^2), `P2.kernel.234 = -89181388800`,

as identities of polynomials in nine variables. The constants c depend only on the normalisation of the transvectants. The last two kernels agree up to scale with the polynomials in Appendix B of [PMOLK].

**Theorem 7.** This theorem concerns contractions of exactly three multipoles (triple contractions) of degrees l1, l2, l3 with l1+l2+l3 odd. (a) If two of the degrees are equal, the triple contraction is antisymmetric in the two corresponding factors, so it vanishes when both use the same radial channel. (b) If all points of X have the same norm, every triple contraction of odd type with a repeated degree vanishes, for all choices of channels. (c) The smallest odd triple with distinct degrees satisfying the triangle inequality is (2,3,4), and it is the only one with sum 9. Contractions of four or more multipoles are not covered, see Theorem 9.

*Proof.* Exchanging the two factors of a coupling l tensor l -> L multiplies it by (-1)^(2l-L) = (-1)^L, and L is odd here. On a single shell M_(a,l) = r^(2a) M_(0,l), so (b) follows from (a). For (c): distinct degrees with smallest degree 1 are (1,l,l+1), of even sum. With smallest degree 2 they are (2,l,l+1) and (2,l,l+2) with l >= 3, of sum 2l+3 (odd) and 2l+4 (even), so the first is (2,3,4). A smallest degree of 3 or more gives a sum of at least 3+4+5 = 12. QED

So the triples (1,1,1), (1,2,2) and (2,2,3) are useful only with at least two radial channels. Among the `P2.odd_triples_sum13 = 16` odd triples with sum at most 13, only `P2.odd_distinct_sum13 = 4` have distinct degrees.

## 6. The ladder of chiral clusters

All clusters below have integer coordinates and centroid 0. O(a,b,c) is the orbit {(a,b,c), (a,-b,-c), (-a,b,-c), (-a,-b,c)} of the group D2, and T(a,b,c) is the union of O over the cyclic permutations of (a,b,c).

| Cluster | Points | Proper, improper symmetries | First odd triple |
|---|---|---|---|
| T1 | (1,0,0), (0,2,0), (0,0,3), (-1,-2,-3); 4 points | `P2.symmetry.T1 = 1,0` | `P2.first.T1 = 111` |
| T2 | (1,0,-1), (-1,0,-1), (1,2,1), (-1,-2,1); 4 points | `P2.symmetry.T2 = 2,0` | `P2.first.T2 = 122` |
| T3 | O(1,2,3) and (2,0,0), (-2,0,0); 6 points | `P2.symmetry.T3 = 4,0` | `P2.first.T3 = 223` |
| T4 | O(1,2,3); 4 points | `P2.symmetry.T4 = 4,0` | `P2.first.T4 = 234` |
| T5 | T(1,2,3); 12 points | `P2.symmetry.T5 = 12,0` | `P2.first.T5 = 346` |

**Theorem 8.** (a) On each cluster every contraction of three multipoles with a smaller odd degree sum vanishes, for all radial channels, and the listed one does not vanish for suitable channels. (b) For all real a, b, c, d, with V = (a^2-b^2)(b^2-c^2)(c^2-a^2), U = a^4+b^4+c^4 and P = a^2b^2+b^2c^2+c^2a^2:

* on O(a,b,c), generically 4 points: I_234 = C1 abc V, `P2.closed.disphenoid_234 = -79906524364800`;
* on O(a,b,c) with (d,0,0), (-d,0,0), generically 6 points, channels (0,1,0): I_223 = C2 abc d^2 (d^2-a^2-b^2-c^2)(b^2-c^2), `P2.closed.six_atom_223 = -2123366400`;
* on T(a,b,c), generically 12 points: I_346 = C3 abc V (2U - 6P) = 2 C3 abc V (U - 3P), `P2.closed.twelve_atom_346 = 405992137403211448320000`.

In (b) every multipole is a sum over the points as they are listed: the four points displayed in the definition of O, these four and the axial pair, and the lists of O(a,b,c), O(b,c,a) and O(c,a,b) one after the other. Points that coincide count with multiplicity, and in this sense the identities hold for all real parameters. The numbers 4, 6 and 12 count distinct points for generic parameters only: O(1,0,0) has `P2.distinct.O.1,0,0 = 2` distinct points, O(1,2,3) with the axial pair at d = 0 has `P2.distinct.axial.1,2,3,0 = 5`, and T(1,1,1) has `P2.distinct.T.1,1,1 = 4`.

(c) A disphenoid O(a,b,c) with four distinct points not in a plane is chiral if and only if I_234 is nonzero on it.

*Proof.* (b) was verified as polynomial identities. The structure is as follows. For the group D2 all multipoles with l = 1 vanish, M_(a,2) is diagonal and M_(0,3) is a multiple of xyz. For the group T the multipoles with l = 1, 2, 5 vanish. (a) T1 has four shells `P2.shells.T1 = 1,4,9,14`, and M_(a,1) = sum_(i<=3) (r_i^(2a) - r_4^(2a)) x_i. So the determinant for channels 1,2,3 is a Vandermonde determinant times det[x_1,x_2,x_3], which is nonzero. T2 has a twofold axis, so all dipoles are parallel and I_111 = 0. On T3 and T4 all dipoles vanish, which removes the triples with a degree 1, and then (2,2,3) is the first possible. T4 lies on one shell, `P2.shells.T4 = 14`, so Theorem 7 applies. T5 also lies on one shell, and without the degrees 1, 2, 5 the first distinct odd triple is (3,4,6). A cluster with s shells needs only the channels 0,...,s-1, because the others are linear combinations of these; the finite check with channels 0 to 3 is therefore complete. (c) If abc V is nonzero then I_234 is nonzero and the disphenoid is chiral. If abc = 0 the points are coplanar. If a^2 = b^2 then exchanging the first two coordinates, combined with a sign change if a = -b, is an improper symmetry, and similarly for the other pairs. QED

*Relation to earlier work.* Most mechanisms of the ladder are known and are tagged `N0`. Harris, Kamien and Lubensky [HKL], equations 10 to 18, treat the four point family O(a,b,c) with I_234 proportional to abc V and its chirality condition, the twelve point family T(a,b,c) with I_346, all contractions of three different degrees with odd sum, and the contraction (2,2,3) of two different second-rank tensors. Their equations 8 and 25 contain the mechanisms (1,1,1) and (1,2,2). The part tagged `N1_prov` is the uniform treatment: one exact normalisation with integer coefficients for all of T1 to T5, the vanishing of every smaller odd triple in all radial channels, the constants C1, C2, C3, and the correction that follows.

*Correction of a published factor.* Equation 16 of [HKL], in arXiv version 2, prints the quartic factor of I_346 on T(a,b,c) as U - 4P. The exact factor is U - 3P. At (1,2,3) and (1,2,4) the factor U - 3P has the values `P2.quartic.at_123 = -49` and `P2.quartic.at_124 = 21`, while U - 4P has the values `P2.quartic.cited_at_123 = -98` and `P2.quartic.cited_at_124 = -63`. The two pairs are not proportional, so this is an algebraic correction and not a change of normalisation: the values of I_346/(abc V) computed directly on the two clouds of 12 points agree with U - 3P up to one constant, and with U - 4P for no constant.

The ratio can also be seen without computing values. On T(a,b,c) the multipole M_(0,4) is a multiple of a fixed form. That multiple is the quartic factor up to a constant, and it is harmonic in (a,b,c), because every (x.n)^4 is harmonic in x. The Laplacian of U is 12(a^2+b^2+c^2) and that of P is 4(a^2+b^2+c^2), so U - rP is harmonic only for r = 3. The other conclusions of [HKL] on this family, namely that M_2 vanishes and that I_346 changes sign under inversion, are not affected.

The exact values and the gaps |I(X) - I(-X)| on the clusters are: T1 `P2.value.T1 = -14976000`, `P2.margin.T1 = 29952000`; T2 `P2.value.T2 = -4718592`, `P2.margin.T2 = 9437184`; T3 `P2.value.T3 = -2548039680000`, `P2.margin.T3 = 5096079360000`; T4 `P2.value.T4 = -57532697542656000`, `P2.margin.T4 = 115065395085312000`; T5 `P2.value.T5 = -28646805215170599793459200000`, `P2.margin.T5 = 57293610430341199586918400000`.

All values were found unchanged under seven rational rotations, whose reduced common denominators are `P2.rotation_denominators = 1,25,25,49,81,81,25`.

*Controls.* The regular tetrahedron O(1,1,1) and the disphenoid O(1,1,3) are achiral, with symmetry counts `P2.symmetry.C1 = 12,12` and `P2.symmetry.C2 = 4,4`. All odd triples with sum at most 13 vanish on them (channels 0 and 1), although the determinant of three labelled vertices does not: its absolute value is `P2.control_det.C1 = 4` and `P2.control_det.C2 = 12`. A nonzero labelled determinant is not evidence of chirality of an unlabelled cloud.

**Theorem 9.** On O(a,b,c), I_223(M_2, (M_2,M_2)_2, M_3) = C4 abc V with `P2.closed.disphenoid_2223 = -4892236185600`, where (M_2,M_2)_2 is the second transvectant. So an invariant of order four with degrees at most 3 separates the chiral disphenoids. No invariant of any order built from multipoles of degree at most 2 does.

*Proof.* The formula was verified symbolically. The multipoles of degrees 0 and 2 are even, and that of degree 1 vanishes on O(a,b,c), so all of them agree on X and -X. QED

Hence the need for degree 4 on the disphenoid is a statement about contractions of three multipoles. The exact trade is order 3 with band limit 4, or order 4 with band limit 3, and band limit 3 is optimal.

## 7. Least degree, and no universal band limit

**Theorem 10.** Let p be a polynomial in the coordinates of n points in R^3, invariant under SO(3) and under permutations of the points, and odd under X -> -X. (a) Let SO(3) act about a fixed origin and assume no translation invariance. If p is not zero then its degree is at least 7. (b) If p is also invariant under translations and not zero, its degree is at least 9. Both bounds are attained for n = 4.

*Proof.* We may take p homogeneous, of odd degree by Theorem 6. Permutation invariant polynomials are generated by the power sums sum_i m(x_i) with m a monomial. These are the components of the M_(a,l), of degree 2a+l. A homogeneous lift of p to the free polynomial algebra on these components can be averaged over SO(3) without changing its image, so p is the image of an invariant of the free algebra; relations between the power sums of finitely many points can only lower dimensions. Translation invariant p are determined by their values on centred clouds, where M_(0,1) = 0. So p is the image of an SO(3)-invariant in the polynomial algebra on the spaces V_l placed in degree 2a+l, with a, l >= 0 and 2a+l >= 1, omitting (a,l) = (0,1) in case (b). The dimensions of these invariants are the coefficient of z^0 minus the coefficient of z^1 in the character series. In degrees 0 to 11 they are

* all clouds: `P2.count_uncentred = 1,0,2,0,7,0,23,3,77,32,261,181`;
* centred clouds: `P2.count_centred = 1,0,1,0,3,0,8,0,22,4,62,22`.

The first nonzero odd entries are at `P2.min_degree_uncentred = 7` and `P2.min_degree_centred = 9`. The smaller odd degrees, each inspected separately and each of dimension 0, are `P2.empty_odd_degrees_uncentred = 1,3,5` for all clouds and `P2.empty_odd_degrees_centred = 1,3,5,7` for centred clouds.

For attainment in (a) take I_122 with channels 0,0,1 on (1,0,0), (0,2,0), (0,0,1), (1,1,2), with value `P2.value_uncentred = -55296`. For (b) take I_234 of the centred cloud, which is nonzero on T4. QED

*Scope.* The dimensions above are those of the free algebra on the multipole components. They are not the dimensions of the invariants in the coordinates of four points, which can be smaller because of relations; for a lower bound on the degree the free algebra suffices. The theorem is about the existence of a nonzero polynomial that is invariant under rotations and odd under inversion. It does not provide a universal chirality detector: by Theorem 8 the invariant I_234 of degree 9 vanishes on the chiral cluster T5, where M_2 is zero, and by Theorem 11 no finite band limit suffices. In (a) the origin is part of the data, and a nonzero value does not even certify that the cloud is chiral. The invariant used in (a) has the value `P2.value_fixed_origin_triangle = -18432` on the three points (1,0,0), (1,1,0), (0,0,1), which form a planar and hence achiral set. After centring, all odd triples of Section 5 with sum at most 13 vanish on it (channels 0 and 1).

Harris, Kamien and Lubensky [HKL] note that the expression of order nine is the lowest one built from the simple moments M_(0,l) of a centred molecule. Part (b) extends this to all radial channels and to contractions of any order.

For labelled points the least degree is 3, attained by the determinant. Three points or fewer are always achiral after centring, so n = 4 is the first case of interest.

**Theorem 11.** For every B there is a finite chiral cloud on the unit sphere with centroid 0 for which all multipoles M_(a,l) with 1 <= l <= B vanish. So no family of permutation invariant functions of the multipoles of degree at most B separates every chiral cloud from its mirror image.

*Proof.* By [SZ] there are spherical designs Y1, Y2 of strength B (B >= 1) of every sufficiently large size. Take |Y1| odd and |Y2| different from |Y1|, both spanning R^3, and X = g1 Y1 u g2 Y2 with g1, g2 in SO(3) such that the union is disjoint. The multipoles of degree 1 to B vanish. Suppose X has an improper symmetry for all (g1,g2) in a dense set. There are finitely many permutations of the points, each defines a closed algebraic condition, and SO(3)^2 is irreducible, so one permutation s works for all (g1,g2). It preserves inner products. Inner products inside a block do not depend on (g1,g2), those between blocks do, so s maps blocks to blocks and, by the sizes, each block to itself. The isometry is then g1 s1 g1^(-1) = g2 s2 g2^(-1), with fixed improper symmetries s1 of Y1 and s2 of Y2, for all g1, g2. So s1 commutes with SO(3) and s1 = -I. But |Y1| is odd, so -Y1 is not Y1, a contradiction. QED

T5 is an explicit cloud for B = 2.

# Part III. F2 homology of surface and colour codes

## 8. Homological equivalence with certificates

Let H_X and H_Z be matrices over F2 with n columns and H_X H_Z^T = 0. Put C_2 -> C_1 -> C_0 with d_2 = H_X^T and d_1 = H_Z. Then H_1 = ker H_Z / rowspan H_X has dimension k = n - rank H_X - rank H_Z. A logical basis is a pair (L_X, L_Z) of k x n matrices with H_Z L_X^T = 0, H_X L_Z^T = 0 and L_X L_Z^T = I. It exists because the pairing of ker H_Z / rowspan H_X with ker H_X / rowspan H_Z is perfect.

**Theorem 12.** Let H_Z e1 = H_Z e2 and z = e1 + e2. The following are equivalent: (i) [z] = 0 in H_1; (ii) L_Z z = 0; (iii) there is c with c H_X = z. Exactly one of two types of certificate exists: either an exact cycle certificate, that is a vector c as in (iii), or a cocycle obstruction, that is a row of L_Z with product 1 with z. The type is unique, the witness need not be: several vectors c occur when the rows of H_X are dependent, and several rows of L_Z may have product 1 with z when k > 1. If the rows of H_X are independent, c is unique.

*Proof.* (i) and (iii) are the same by definition, and (iii) implies (ii) since H_X L_Z^T = 0. Let S = rowspan H_X and W = {z : H_Z z = 0, L_Z z = 0}, so S is contained in W. The rows of L_Z are independent modulo rowspan H_Z, because L_X annihilates H_Z and pairs with L_Z to the identity. So dim W = n - rank H_Z - k = rank H_X = dim S, and W = S. QED

For two chains with the same syndrome, conditions (ii) and (iii) are each sufficient; requiring both adds nothing. The verifier evaluates them by different routes: a pairing, and an elimination that returns c.

| Code | n, k, distance | rank H_X, rank H_Z | chains of least weight in nonzero classes |
|---|---|---|---|
| surface, d = 3 | `P3.params.surface_d3 = 9,1,3` | `P3.ranks.surface_d3 = 4,4` | `P3.min_weight_logicals.surface_d3 = 8` |
| surface, d = 5 | `P3.params.surface_d5 = 25,1,5` | `P3.ranks.surface_d5 = 12,12` | `P3.min_weight_logicals.surface_d5 = 52` |
| surface, d = 7 | `P3.params.surface_d7 = 49,1,7` | `P3.ranks.surface_d7 = 24,24` | not enumerated |
| colour, d = 3 (Steane) | `P3.params.color_d3 = 7,1,3` | `P3.ranks.color_d3 = 3,3` | `P3.min_weight_logicals.color_d3 = 7` |
| colour, d = 5 | `P3.params.color_d5 = 19,1,5` | `P3.ranks.color_d5 = 9,9` | `P3.min_weight_logicals.color_d5 = 36` |
| colour, d = 7 | `P3.params.color_d7 = 37,1,7` | `P3.ranks.color_d7 = 18,18` | `P3.min_weight_logicals.color_d7 = 140` |
| toric, 3 x 3 (control, k = 2) | `P3.params.toric_3 = 18,2,3` | `P3.ranks.toric_3 = 8,8` | `P3.min_weight_logicals.toric_3 = 6` |

What was checked. For all seven codes and for both X and Z chains, the equality W = S was verified by ranks, which proves the theorem for every pair of chains of these codes. Independently, all pairs with equal syndrome were enumerated for d = 3 and all cycles for d = 5. These two loops use the X convention only, that is, X chains with syndrome H_Z e and boundaries in the row space of H_X; the Z chains are covered by the rank proof, which was carried out for both types. The pairs for d = 3 number `P3.exhaustive_pairs.surface_d3 = 16384` for the surface code and `P3.exhaustive_pairs.color_d3 = 2048` for the Steane code. The cycles for d = 5 number `P3.cycles.surface_d5 = 8192` and `P3.cycles.color_d5 = 1024`, which covers all pairs by linearity. For d = 7 and the toric code the enumeration is a structured sample only: `P3.structured_cases.surface_d7 = 5252`, `P3.structured_cases.color_d7 = 2320`, `P3.structured_cases.toric_3 = 528`. Distances were found by enumeration of the nonzero classes, except for the surface code with d = 7; for all three surface codes they were also found, for both chain types, by a shortest path search in the double cover of the matching graph.

## 9. Restriction and coupling of the triangular colour code

The hexagonal triangular colour code has H_X = H_Z = the face-qubit incidence matrix, with faces coloured 0, 1, 2. Let K be the dual complex: qubits are triangles, faces are interior vertices, and three outer vertices v_0, v_1, v_2, one of each colour, are added where a qubit lacks a face of that colour. K is a triangulated disc whose boundary is the triangle v_0 v_1 v_2, and each triangle has one vertex of each colour. For d = 3, 5, 7 the verifier tests this directly: K is connected, no triangle is repeated, every edge lies in one or two triangles, exactly three edges lie in one, the link of every interior vertex is a cycle, the link of every outer vertex is a path, and the Euler characteristic is 1. Vertices, edges and triangles number `P3.disc.d3 = 6,12,7`, `P3.disc.d5 = 12,30,19`, `P3.disc.d7 = 21,57,37`, with `P3.interior.d3 = 3`, `P3.interior.d5 = 9`, `P3.interior.d7 = 18` interior vertices. The definitions below apply to every triangulated disc K with triangular boundary and a proper colouring by three colours: the qubits are the triangles of K, and the checks of both types are the stars of its interior vertices.

For a colour c let S_c be the complex with 2-cells the faces of colour c, 1-cells the edges of K without a vertex of colour c, and 0-cells the faces of the other two colours; the outer vertices are deleted. Each qubit is sent to its edge without colour c, a face of colour c to its 2-cell, and a face of another colour to zero in degree 2 and to its 0-cell in degree 0. Call this map pi_c. S_c has (n+1)/2 edges; edges, 0-cells and 2-cells number `P3.restricted.d3 = 4,2,1`, `P3.restricted.d5 = 10,6,3`, `P3.restricted.d7 = 19,12,6`.

**Theorem 13.** Let K be a triangulated disc whose boundary is a triangle v_0 v_1 v_2 and whose vertices are properly coloured with three colours, and let F be the number of its interior vertices. Then K has T = 2F+1 triangles and, for each colour c, (T+1)/2 = F+1 edges without colour c. Both H_1(colour code) and H_1(S_c) have dimension 1, and pi_c is a chain map that induces an isomorphism H_1(colour code) -> H_1(S_c). Hence two chains with equal syndrome are homologous in the colour code if and only if their images are homologous in S_c, for any one colour c.

*Proof.* Colour the outer vertices so that v_c has colour c, and write F_c for the number of interior vertices of colour c. The proof uses no table.

*Counting.* Let E be the number of edges and T the number of triangles of K. Three edges lie in one triangle and all others in two, so 3T = 2E - 3. The Euler characteristic gives F + 3 - E + T = 1. Hence T = 2F+1. Every triangle has exactly one edge without colour c. Each such edge lies in two triangles, except the one edge of the boundary without colour c, which lies in one. So there are (T+1)/2 = F+1 of them. We call them the retained edges, and the exceptional one the outer edge e_c.

*Chain map.* Degree one: the end points of the edge of a qubit are its two vertices of the other colours. Degree two: the retained edges in the star of a vertex of colour c form its link. Around an interior vertex of another colour each retained edge lies in two triangles of the star, so the image is zero.

*Checks commute.* The link of an interior vertex is a cycle whose vertices alternate between two colours, so the star has an even number of triangles. Two different interior vertices have either no common triangle or, if they are joined by an edge, exactly two, because the only edges in one triangle join outer vertices. So H_X H_Z^T = 0. In the same way every link of colour c has even degree at every vertex, so S_c is a complex.

*Source.* Let a sum of stars of interior vertices, with coefficients m_w, be zero, and put m = 0 at the three outer vertices. Then the three coefficients at the vertices of any triangle add up to 0. Two triangles with a common edge therefore have equal coefficients at the two vertices opposite to that edge, and these have the same colour. The dual graph of a disc is connected, so for each colour the coefficient is the same in all triangles. It is 0 for a triangle that contains the outer vertex of that colour. So all coefficients vanish, the F stars are independent, and H_1(colour code) has dimension T - 2F = 1.

*Target.* First consider the graph of the retained edges, with the two outer end points of e_c restored. Passing from a triangle to one with a common edge either keeps the retained edge or moves to a retained edge with a common vertex. So the graph is connected, and a relation between the incidence rows of its vertices has the same coefficient at all of them. A relation between the rows of the interior vertices only has coefficient 0 at the outer ones, so it is trivial, and the F - F_c rows of d_1 are independent. Next let a sum of links of interior vertices of colour c be zero, and put the coefficient 0 at v_c. A retained edge in two triangles shows that the coefficients at the two opposite vertices of colour c are equal, and two triangles whose common edge contains a vertex of colour c share that vertex. By connectedness of the dual graph all coefficients are equal, hence equal to the value 0 at v_c. So the F_c rows of d_2 are independent, and H_1(S_c) has dimension (F+1) - (F-F_c) - F_c = 1.

*Isomorphism.* Let z be the sum of all triangles. It is a cycle, since every interior star is even. Its image contains every retained edge other than e_c twice and e_c once, so pi_c(z) = e_c. Let phi be the cochain that is 1 on all retained edges. It vanishes on every link of colour c, because these have even length, so it is a cocycle, and phi(e_c) = 1. Hence e_c is not a boundary in S_c, and therefore z is not a boundary either. The induced map sends the nonzero class [z] to the nonzero class [e_c]. Both spaces have dimension 1, so it is an isomorphism. The statement on two chains follows by applying it to their sum. QED

**Theorem 14.** (a) The joint map (pi_0, pi_1, pi_2) is injective on C_1. Its image is the set of triples (x_0,x_1,x_2) such that at every vertex of K, outer vertices included, the total number of edges is even. (b) Let a be a colour and b, c the others. The joint map (pi_b, pi_c) has kernel spanned by the F_a faces of colour a, and

  0 -> F2^(F_a) -> C_1(colour) -> C_1(S_b) (+) C_1(S_c) -> F2^(F_a + 1) -> 0

is exact, where (+) is the direct sum and the last map compares the degrees of the two chains at the interior vertices of colour a and at v_a.

*Proof.* (a) Each edge of K misses exactly one colour, so the joint map is the simplicial boundary C_2(K) -> C_1(K). As K is a disc, H_2(K) = H_1(K) = 0, so the map is injective with image the 1-cycles of K. (b) Every triangle has exactly one vertex of colour a. If both images of x vanish then x is constant on the star of each vertex of colour a, and zero on the star of v_a because that star contains outer edges. So x is a sum of faces of colour a, and these have disjoint supports. The compositions are zero. Each edge in S_b or S_c has exactly one vertex of colour a, so the F_a + 1 comparison maps have disjoint nonempty supports and are independent. Finally F_a - n + (n+1) - (F_a+1) = 0. QED

So the colour code is two restricted surface codes glued along their common colour, up to stabilisers of that colour. This is the chain-level form, with boundary, of the unfolding in [KYP]. The number of edges of K, the rank of the coupling relations and n are `P3.coupled.d3 = 12,5,7`, `P3.coupled.d5 = 30,11,19`, `P3.coupled.d7 = 57,20,37`.

**Theorem 15.** For d = 3, 5, 7 and every colour c, the complex S_c has a nontrivial cycle of weight 1, the outer edge without colour c: `P3.systole.d3 = 1`, `P3.systole.d5 = 1`, `P3.systole.d7 = 1`. The least weight of a nontrivial cocycle is (d+1)/2 at these three distances, that is 2, 3, 4: `P3.cosystole.d3 = 2`, `P3.cosystole.d5 = 3`, `P3.cosystole.d7 = 4`.

The first part holds for every K as in Theorem 13, because the proof of that theorem shows that the outer edge is a nontrivial cycle. The formula (d+1)/2 for the cocycles is a finite computation, verified at d = 3, 5, 7 only. The corner qubit maps to that outer edge, both of whose end points are deleted. So the restriction decides homology exactly but does not preserve distance, and one restricted complex is not by itself a code of distance d in the same sense. Whether (d+1)/2 persists for all odd d was not proved.

# Part IV. Ledger of sharpness and refutations

The following natural expectations were tested and found false, or true only with a correction.

1. "The derivative of D^l at the identity is nonzero for l = 0,...,4." False for l = 0; true exactly for l >= 1.
2. "C (D tensor D) = D C on R^4." True on S^3. On R^4 the factor |q|^(2(l1+l2-L)) is needed.
3. "The identity singularity is removable." True for composites. False for the angle and the axis themselves.
4. "The lift to S^3 is needed for smoothness." False. D^l is a polynomial of degree l in the entries of R.
5. "Orthonormal D^l must contain square roots." False for every l by Theorem 2. For normalised coupling matrices it is true in `P1.cg_irrational_isometries = 53` of the 65 cases.
6. "Contractions of type (1,2,2) and (2,2,3) of the multipoles detect chirality." They vanish identically on one radial channel, and on every single-shell cloud.
7. "Higher degrees are strictly necessary once lower odd triples vanish." True for contractions of three multipoles, false for order four (Theorem 9).
8. "A nonzero labelled determinant detects chirality." False, see the controls in Section 6.
9. "A fixed list of odd triples detects all chiral clouds." False by Theorem 11.
10. "The pairing test and the stabiliser test are both needed." Each one suffices for equal syndromes.
11. "The restriction of a colour code is a surface code of the same distance." False by Theorem 15.

Limits. Theorems 1 to 3 are proved for all l; explicit matrices and symbolic checks cover l <= 4. Theorem 5 is checked for degrees up to 4. Theorems 13 and 14 are proved for every triangulated disc of the stated type; that the dual complex of the triangular code is such a disc was verified for d = 3, 5, 7 through the local conditions listed in Section 9 (connectedness, edge degrees, boundary, vertex links) together with the Euler characteristic. The formula (d+1)/2 of Theorem 15 was verified at d = 3, 5, 7 only. No statement is made about decoders, noise models or physical accuracy.

## References

* [D] N. Delfosse, Decoding color codes by projection onto surface codes, arXiv:1308.6207.
* [KYP] A. Kubica, B. Yoshida, F. Pastawski, Unfolding the color code, arXiv:1503.02065.
* [BM] H. Bombin, M. A. Martin-Delgado, Topological quantum distillation, arXiv:quant-ph/0605138.
* [DKLP] E. Dennis, A. Kitaev, A. Landahl, J. Preskill, Topological quantum memory, arXiv:quant-ph/0110143.
* [PMOLK] E. Pisanty, N. Mayer, A. Ordonez, A. Loehr, M. Khokhlova, Chiral moments make chiral measures, arXiv:2603.26793. Contains the multipole triple products, the statement that the first example with three different ranks is (2,3,4), the use of radial channels for equal ranks, and examples on which such measures vanish.
* [HDPD] S. Hordan, H. Derksen, M. Petrache, N. Dym, Degree bounds for separating polynomial and neural invariants for point clouds, arXiv:2610.26612. Contains the parity argument for products of harmonics and degree bounds for separation, a different question from Theorem 10.
* [HKL] A. B. Harris, R. D. Kamien, T. C. Lubensky, Molecular chirality and chiral parameters, arXiv:cond-mat/9901174. Equations 10 to 18 contain the four and twelve point families, the contractions (2,3,4) and (3,4,6), and the contraction (2,2,3) of two second-rank tensors. Equation numbers refer to version 2.
* [K] R. Kakarala, The bispectrum as a source of phase-sensitive invariants for Fourier descriptors: a group-theoretic approach, arXiv:0902.0196.
* [B] M. Boyle, How should spin-weighted spherical functions be defined?, arXiv:1604.08140. Wigner matrices as functions of quaternions.
* [SZ] P. D. Seymour, T. Zaslavsky, Averaging sets: a generalization of mean values and spherical designs, Adv. Math. 52 (1984) 213-240.
* [S] J.-P. Serre, A Course in Arithmetic, Springer, 1973, Chapter IV.

## Appendix A. Verified facts

- `P1.angle_slopes = 2,-2`
- `P1.basis_norm.l0 = 1`
- `P1.basis_norm.l1 = 1`
- `P1.basis_norm.l2 = 12`
- `P1.basis_norm.l3 = 60`
- `P1.basis_norm.l4 = 6720`
- `P1.cg_class.1,1,1 = 2`
- `P1.cg_class.1,1,2 = 6`
- `P1.cg_class.2,2,3 = 10`
- `P1.cg_count = 65`
- `P1.cg_irrational_isometries = 53`
- `P1.cg_max_degree = 4`
- `P1.cg_rational_isometries = 12`
- `P1.composite_limit = 1/2`
- `P1.degree_formula = 2l`
- `P1.gram_exponent = 4l`
- `P1.hurwitz_units = 24`
- `P1.integral_terms.l4 = 2883`
- `P1.jacobian_exponent = 4l-2`
- `P1.jacobian_formula = 4l(2l+1)`
- `P1.jacobian_square.l0 = 0`
- `P1.jacobian_square.l1 = 12`
- `P1.jacobian_square.l2 = 40`
- `P1.jacobian_square.l3 = 84`
- `P1.jacobian_square.l4 = 144`
- `P1.orthonormal_den.l0 = 1`
- `P1.orthonormal_den.l1 = 1`
- `P1.orthonormal_den.l2 = 3`
- `P1.orthonormal_den.l3 = 75`
- `P1.orthonormal_den.l4 = 35`
- `P1.pade1_error = 16/525`
- `P1.pade1_least_denominator = 2/5`
- `P1.pade1_p = 1,-2/15`
- `P1.pade1_q = 1,-4/5`
- `P1.pade2_error = 128/72765`
- `P1.pade2_least_denominator = 3/14`
- `P1.pade2_p = 1,-2/3,8/315`
- `P1.pade2_q = 1,-4/3,8/21`
- `P1.pole_order_squared = 2`
- `P1.racah_entries = 1439`
- `P1.taylor = 1,2/3,8/15,16/35,128/315`
- `P1.weight_classes.l1 = 1`
- `P1.weight_classes.l2 = 3,3`
- `P1.weight_classes.l3 = 6,15,10`
- `P1.weight_classes.l4 = 10,5,70,35`
- `P2.attaining_points = 4`
- `P2.closed.disphenoid_2223 = -4892236185600`
- `P2.closed.disphenoid_234 = -79906524364800`
- `P2.closed.six_atom_223 = -2123366400`
- `P2.closed.twelve_atom_346 = 405992137403211448320000`
- `P2.control_det.C1 = 4`
- `P2.control_det.C2 = 12`
- `P2.count_centred = 1,0,1,0,3,0,8,0,22,4,62,22`
- `P2.count_uncentred = 1,0,2,0,7,0,23,3,77,32,261,181`
- `P2.distinct.O.1,0,0 = 2`
- `P2.distinct.T.1,1,1 = 4`
- `P2.distinct.axial.1,2,3,0 = 5`
- `P2.empty_odd_degrees_centred = 1,3,5,7`
- `P2.empty_odd_degrees_uncentred = 1,3,5`
- `P2.even_triples = 9`
- `P2.first.T1 = 111`
- `P2.first.T2 = 122`
- `P2.first.T3 = 223`
- `P2.first.T4 = 234`
- `P2.first.T5 = 346`
- `P2.first_distinct = 234`
- `P2.kernel.111 = 32`
- `P2.kernel.122 = -18432`
- `P2.kernel.223 = 13271040`
- `P2.kernel.234 = -89181388800`
- `P2.margin.T1 = 29952000`
- `P2.margin.T2 = 9437184`
- `P2.margin.T3 = 5096079360000`
- `P2.margin.T4 = 115065395085312000`
- `P2.margin.T5 = 57293610430341199586918400000`
- `P2.min_degree_centred = 9`
- `P2.min_degree_uncentred = 7`
- `P2.odd_distinct_sum13 = 4`
- `P2.odd_triples_sum13 = 16`
- `P2.points.C1 = 4`
- `P2.points.C2 = 4`
- `P2.points.T1 = 4`
- `P2.points.T2 = 4`
- `P2.points.T3 = 6`
- `P2.points.T4 = 4`
- `P2.points.T5 = 12`
- `P2.quartic.at_123 = -49`
- `P2.quartic.at_124 = 21`
- `P2.quartic.cited_at_123 = -98`
- `P2.quartic.cited_at_124 = -63`
- `P2.quartic.cited_ratio = 4`
- `P2.quartic.coefficients = 2,-6`
- `P2.quartic.ratio = 3`
- `P2.rotation_denominators = 1,25,25,49,81,81,25`
- `P2.shells.C1 = 3`
- `P2.shells.C2 = 11`
- `P2.shells.T1 = 1,4,9,14`
- `P2.shells.T2 = 2,6`
- `P2.shells.T3 = 4,14`
- `P2.shells.T4 = 14`
- `P2.shells.T5 = 14`
- `P2.symmetry.C1 = 12,12`
- `P2.symmetry.C2 = 4,4`
- `P2.symmetry.T1 = 1,0`
- `P2.symmetry.T2 = 2,0`
- `P2.symmetry.T3 = 4,0`
- `P2.symmetry.T4 = 4,0`
- `P2.symmetry.T5 = 12,0`
- `P2.value.T1 = -14976000`
- `P2.value.T2 = -4718592`
- `P2.value.T3 = -2548039680000`
- `P2.value.T4 = -57532697542656000`
- `P2.value.T5 = -28646805215170599793459200000`
- `P2.value_fixed_origin_triangle = -18432`
- `P2.value_uncentred = -55296`
- `P3.cosystole.d3 = 2`
- `P3.cosystole.d5 = 3`
- `P3.cosystole.d7 = 4`
- `P3.cosystole_formula = (d+1)/2`
- `P3.coupled.d3 = 12,5,7`
- `P3.coupled.d5 = 30,11,19`
- `P3.coupled.d7 = 57,20,37`
- `P3.cycles.color_d5 = 1024`
- `P3.cycles.surface_d5 = 8192`
- `P3.disc.d3 = 6,12,7`
- `P3.disc.d5 = 12,30,19`
- `P3.disc.d7 = 21,57,37`
- `P3.exhaustive_pairs.color_d3 = 2048`
- `P3.exhaustive_pairs.surface_d3 = 16384`
- `P3.interior.d3 = 3`
- `P3.interior.d5 = 9`
- `P3.interior.d7 = 18`
- `P3.min_weight_logicals.color_d3 = 7`
- `P3.min_weight_logicals.color_d5 = 36`
- `P3.min_weight_logicals.color_d7 = 140`
- `P3.min_weight_logicals.surface_d3 = 8`
- `P3.min_weight_logicals.surface_d5 = 52`
- `P3.min_weight_logicals.toric_3 = 6`
- `P3.params.color_d3 = 7,1,3`
- `P3.params.color_d5 = 19,1,5`
- `P3.params.color_d7 = 37,1,7`
- `P3.params.surface_d3 = 9,1,3`
- `P3.params.surface_d5 = 25,1,5`
- `P3.params.surface_d7 = 49,1,7`
- `P3.params.toric_3 = 18,2,3`
- `P3.ranks.color_d3 = 3,3`
- `P3.ranks.color_d5 = 9,9`
- `P3.ranks.color_d7 = 18,18`
- `P3.ranks.surface_d3 = 4,4`
- `P3.ranks.surface_d5 = 12,12`
- `P3.ranks.surface_d7 = 24,24`
- `P3.ranks.toric_3 = 8,8`
- `P3.restricted.d3 = 4,2,1`
- `P3.restricted.d5 = 10,6,3`
- `P3.restricted.d7 = 19,12,6`
- `P3.restriction_homology = 1`
- `P3.retained_formula = F+1`
- `P3.structured_cases.color_d7 = 2320`
- `P3.structured_cases.surface_d7 = 5252`
- `P3.structured_cases.toric_3 = 528`
- `P3.systole.d3 = 1`
- `P3.systole.d5 = 1`
- `P3.systole.d7 = 1`
- `P3.triangle_formula = 2F+1`
