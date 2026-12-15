# Complete Classification of a Two-Parameter Family of Binomial Supercongruences Modulo p^{3r}

**Ahraz Arifuddin**

## Abstract

For integers s ≥ 1, m ∈ ℤ, a rational parameter c, primes p ≥ 5 and n, r ≥ 1, consider the binomial sum

v_{m,s}(N; c) = Σ_{k=0}^{N} c^{N−k} C(N,k) C(mN+sk, sk) C(2k,k)

and its tower difference Δ = v_{m,s}(np^r; c) − v_{m,s}(np^{r−1}; c). We prove that

Δ ≡ 0 (mod p^{3r})

holds for all m ∈ ℤ, all primes p ≥ 5 and all n, r ≥ 1 **if and only if** c = 0, or c = −4 with s ∈ {1, 2}. This resolves Bala's sequences (OEIS A363986, A363988, A363990) uniformly for every integer m, and proves that no nonzero rational deformation of the base rescues any step s ≥ 3: there is no p-adic rescue, and the exponent 3r is sharp (Δ = 2250 = 18·125 at p = 5, m = n = r = 1, s = 2). The structural origin of the s ≤ 2 threshold is traced to the genus of the spectral curve C_s: W² = u^s − λ, which is rational for s ∈ {1,2}, elliptic for s ∈ {3,4}, and hyperelliptic of genus ≥ 2 for s ≥ 5; on the genus-1 side we report a verified exact-arithmetic three-term Atkin–Swinnerton-Dyer-type congruence tied to the CM elliptic curves y² = x³+1 and y² = x³−x, together with the exact locus of all passing cases in a 2,430-case grid and the falsification of the natural generalizations to C(dk,k), d = 3,4. A final section records the basis-collapse principle behind both the arithmetic and the companion geometric positivity certificate, the sharpened Handelman threshold, and four falsifiable open questions. All claims are backed by an exact 2,430-case computational grid and zero-axiom kernel-checked lemmas in Lean 4.36.0.

## 1. Introduction and prior art

Bala's sequences A363985, A363986, A363988 and A363990 record binomial sums of the form

v_m(N) = Σ_{k=0}^{N} (−4)^{N−k} C(N,k) C(mN+2k, 2k) C(2k,k),

together with the supercongruence that the difference v_m(np^r) − v_m(np^{r−1}) is divisible by p^{3r}. Coster (1988) proved the step-one case, Osburn and Sahu (2012) developed the general half-block method for related sums, and Osburn, Sahu and Straub (2016) treated reflected variants; Wentao Li formalized A363985 in Lean, and in November 2026 DiscoCharlie posted a Lean proof of the case m = 2 (A363986) via a different sum involving C(n,j) C(2n,n+j) C(2n+2j,2j) [1,2,3,4,5,6]. What none of these sources provides is uniformity in m across all of ℤ, or a classification of which rational bases c and which steps s admit the tower at all.

This paper proves both. Write

B_s(N,M;c) = Σ_{k=0}^{N} c^{N−k} C(N,k) C(M+sk, sk) C(2k,k),   v_{m,s}(N;c) = B_s(N, mN; c),

with C(x,k) = x(x−1)···(x−k+1)/k! extended to negative integers x, and 0^0 = 1. The main result is the following exact, global classification.

**Theorem B (Classification).** For fixed integers s ≥ 1 and rational c, the congruence

v_{m,s}(np^r; c) − v_{m,s}(np^{r−1}; c) ≡ 0 (mod p^{3r})

holds for all m ∈ ℤ, all primes p ≥ 5 and all n, r ≥ 1 if and only if c = 0, or c = −4 and s ∈ {1, 2}.

Sufficiency actually holds for independent positive multiples N, M of p^r compared with N/p, M/p; the classification requires uniformity in all four quantifiers. At s = 2 the theorem covers A363986, A363988 and A363990 at once. The necessity direction is the new content: for s ≥ 3 every nonzero rational c fails the tower at some prime, so no nonzero p-adic deformation rescues higher steps.

## 2. The bivariate generating function and the quadratic identity

Put S = 1 + 4z and C_j = C(2j, j). Summing first over N ≥ k, then M ≥ 0, and using Σ_j C_j t^j = (1−4t)^{−1/2} gives

Σ_{N,M≥0} B_s(N,M; −4) z^N y^M = 1/(S(1−y)) · (1 − 4z/(S(1−y)^s))^{−1/2}.

For s = 1 this is [S(1−y)(1−yS)]^{−1/2}; for s = 2 it is [S{S(1−y)² − 4z}]^{−1/2}. The decisive identity is the quadratic identity

S(1−y)² − 4z = (1−yS)² − 4z S y².

Expanding the right side about 1−yS, the j-th term is C_j S^{−1/2} (zS)^j y^{2j} (1−yS)^{−2j−1}, and extracting y^M gives C_j C(M,2j) z^j S^{M−j−1/2}. With l = N − j the two reflected summands are

U_j = (−1)^l C(M,j) C_j C_l,    T_j = C(M,2j) C_j 4^l C(M−j−1/2, l),

whose sums over 0 ≤ j ≤ N are respectively B_1 and B_2 at c = −4. Summing the proposed expressions over M via Σ_{M≥0} C(M,j) y^M = y^j/(1−y)^{j+1} recovers the generating function; fixed-N polynomiality in M extends both identities to all integers M. The half-integer factor including 4^l is integral by convolution of S^{M−j} with S^{−1/2}, equivalently by Euler's transformation of the inner hypergeometric series with parameters ((M+1)/2, (M+2)/2; 1) at 4z/S. The kernel-checked lemma `gauge` verifies the quadratic identity in an arbitrary commutative ring, and `generatingFunction` verifies that the two inverse square roots agree on the same branch.

## 3. Sufficiency modulo p^{3r}

The elementary p-adic proof has four parts.

1. **Negative-integer continuity.** It suffices to take M = −L with L a positive multiple of p^r: for fixed N the difference at M = p^r b is a rational polynomial in b, and any integer b is approximated by negative integers b − p^d as d → ∞, using continuity and closedness of p^{3r} ℤ_p.

2. **The carry bound.** Let A_j stand for U_j or T_j, and set t = min(r, v_p(j)) with v_p(0) = ∞. Then v_p(A_j) ≥ 2(r−t) and W_j := j²A_j ∈ p^{2r}ℤ_p. The single factor C(M, sj) supplies r−t by pulling out M/(sj) for j > 0. For each q = p^a with t < a ≤ r, the residue b = j mod q is nonzero; C_j supplies a carry when b > q/2, and when b < q/2 the carry comes from C_l in U_j, while in T_j one uses 4^l C(−L−j−1/2, l) = (−1)^l (2^l/l!) Π_{i=j+1}^{N} (2i−1+2L), whose marked residue (q+1)/2 and partial block b+1, …, q supply the extra factor precisely for 0 < b < q/2.

3. **Unit-index cancellation.** For j ≥ 2 the ratio W_j/W_{j−1} is 1 mod p^{r−a+1} on each open half-block of a level q = p^a, 1 ≤ a ≤ r. On the units of each half, Σ j^{−2} ≡ 0 (mod q): doubling permutes the units, the two halves are identified by negation, and 2, 3 are invertible for p ≥ 5. The half-block partitions nest because p is odd. Replacing W_j by a representative on each level-r half, each coarse sum vanishes modulo p^{2r+r}, and the refinement error from level a+1 to a lies in p^{3r−a} against a sum in p^a, so Σ_{p∤j} A_j = Σ_{p∤j} W_j j^{−2} ≡ 0 (mod p^{3r}).

4. **Scaled terms and the joint Jacobsthal estimate.** Use the relative Jacobsthal ratio congruence [7]: for nonnegative multiples a, b of p, J(a,b) = C(a+b,a)/C((a+b)/p, a/p) ≡ 1 (mod p^{v_p(ab(a+b))}), with J = 1 for a zero argument, and put R(x) = J(x,x). For p | j one rearranges exactly: U_j = (−1)^N (L/(L+j)) C(L+j, j) C_j C_{N−j} and T_j = (−1)^{N−j} (L/(L+2j)) C(L+2j, 2j) (C_j C_{N+L}/C_{j+L}) C(N+L, N−j). The noncentral binomials give J(L, sj) (and, for T_j, J(N−j, j+L)), each of precision at least r+2t. The central factors need joint cancellation via R(x+y) = R(x)R(y) J(2x,2y)/J(x,y)², which gives R(j)R(N−j) ≡ R(N) ≡ 1 for U_j and the analogous relation for T_j, all modulo p^{r+2t}. Combined with the lower bound 2(r−t) this places the termwise difference in p^{3r}, and with the unit cancellation it proves the tower, including j = 0, N. For c = 0 only the endpoint survives: with M ≥ 0, B_s = C_N C(M+sN, sN) has scaling ratio R(N)J(M, sN) of precision at least 3r for every s, and negative M = p^r b follows by the same limiting argument. This completes sufficiency.

## 4. Necessity: no p-adic deformation works

Take n = r = 1 and subtract the m = 0 difference, writing the result as E_m(c). For c ∈ ℤ_p the exact first possible digit is

E_m(c)/p ≡ Σ_{k=1}^{h} ((−1)^{k−1}/k) c^{p−k} C_k [C(m+q_k, q_k) − 1] (mod p),   h = (p−1)/2,  q_k = ⌊sk/p⌋,

because the endpoint k = p cancels modulo p³ by Jacobsthal, C(p,k)/p ≡ (−1)^{k−1}/k, and C_k kills the upper half; for the remaining binomial one extracts X^{sk} from (1+X)^{mp+sk} modulo p via (1+X)^p = 1+X^p, which covers negative m by formal expansion.

For s = 1, 2 all floors vanish. At p = 5 with s = 3, 4 the digit is 2c³m, hence 2m at c = −4: linear and nonzero for a unit base, of least possible positive degree after subtraction. For s ≥ 5 choose a prime s/2 < p ≤ s by Bertrand's postulate (use p = 5 for 5 ≤ s ≤ 9); then the q_k strictly increase with q_h < p, and for a unit c the digit polynomial has nonzero leading coefficient (−1)^{h−1} c^{p−h} C_h/(h q_h!) of degree q_h, so some m breaks the tower.

Nonunits are excluded by perturbation rigidity. For m = 0 put A_N(c) = Σ_k C(N,k) C_k c^{N−k}. If v_p(c) < 0, the monic term in A_p(c) − A_1(c) alone has least valuation. Around b = 0 or b = −4, A_N(b+d) = Σ_{j=0}^{N} C(N,j) d^j A_{N−j}(b) with A_i(b) = (±1)^i C_i. If 0 < e = v_p(d) < ∞ and N = p^a, the j = 1 term has valuation 2a+e (the a carries in doubling p^a − 1), while for j ≥ 2 the valuation is at least 2a + je − v_p(j) − ⌊log_p(2j)⌋, which strictly exceeds 2a+e since v_p(j) + ⌊log_p(2j)⌋ < j−1. Thus at r = e the perturbed difference has valuation 2(r−1)+e < 3r while the unperturbed difference vanishes modulo p^{3r}, so any nonzero admissible c is a unit at the chosen prime. Finally, for s = 1, 2 take p = 5, m = 1: direct expansion gives E_1(c)/25 ≡ 2c⁴+3c³ and 3c⁴+3c²+4c (mod 5) respectively, whose only unit root is 1 ≡ −4 (mod 5); applying the perturbation argument at b = −4 forces exact equality. This proves the classification.

Two explicit falsifications anchor the necessity direction. The proposed deformation c = −27/4 at s = 3, p = 5, m = n = r = 1 gives 158102485/1024 ≡ 15 (mod 125), and replacing C_k by C(3k,k) gives 223801845/1024 ≡ 30 there. The classification applies only to the fixed central factor C(2k,k). The exponent is sharp: at p = 5, m = n = r = 1, s = 2 one has Δ = 2250 = 18·125, so 3r cannot be improved uniformly.

## 5. Structural origin: spectral curve geometry and exact generalizations

**The spectral curve and the genus trichotomy.** Change variables in the radical w² = S(S(1−y)^s − 4z) by W := w/S, u := 1−y, λ := 4z/(1+4z). The spectral curve governing the generating function of Section 2 is the isotrivial superelliptic curve

C_s:  W² = u^s − λ,    g(s) = ⌊(s−1)/2⌋.

Thus s ∈ {1,2} gives genus 0 (a rational curve; the quadratic identity is exactly the factorization for s = 2), s ∈ {3,4} gives genus 1, and s ≥ 5 gives a hyperelliptic curve of genus ≥ 2. For s = 3 the curve is a twist of the CM elliptic curve E_3: y² = x³+1 (j = 0, conductor 36), whose weight-2 Hecke eigenform is the eta quotient η(6τ)⁴ ∈ S_2(Γ_0(36)); for s = 4, C_4: W² = u⁴−1 has Weierstrass model E_4: y² = x³−x (CM by ℚ(i), j = 1728, conductor 32), with eigenform η(4τ)²η(8τ)² ∈ S_2(Γ_0(32)). This genus computation is elementary and exact over ℚ; it is structural motivation, not an independent theorem.

**Exact locus of the passing cases in the 2,430-case grid.** The exhaustive grid of Section 6 (s = 1,…,6, nine primes 5 ≤ p ≤ 31, m = −3,…,5) passes beyond step 2 only in two sharply classified regimes. The baseline is 9/81 for every s ≥ 3, namely exactly the m = 0 rows, where v_{0,s}(N; −4) = (−1)^N C_N loses all s-dependence and satisfies Wolstenholme/Jacobsthal modulo p^{3r}. The remaining 13 non-(m = 0) passing rows decompose into two exact arithmetic mechanisms:

1. **Sporadic harmonic cancellation** (s = 4, p = 7): only k = 2, 3 have nonzero carry q_k = ⌊4k/7⌋ = 1, and their weight sum vanishes modulo 7: −C(4,2)/(2·4²) − C(6,3)/(3·4³) = −3/16 − 5/48 = −7/24 ≡ 0 (mod 7), which elevates v_7(Δ_1) from 1 to ≥ 2 for every m ∈ ℤ.
2. **Jacobsthal genus collapse** (s = kp with p | m): writing m = m′p, Jacobsthal's theorem gives C(m′pN+kpj, kpj) ≡ C(m′N+kj, kj) (mod p³), projecting the genus g(kp) → g(k). Verified exactly: at p = 5, m = 5, the pairs (s, s′) = (5,1), (10,2) pass while (15,3), (20,4) fail, mirroring the genus-1 behavior of s′ = 3, 4; at p = 7, m = 7, s = 7 passes.

**Verified exact-arithmetic finding: the genus-1 CM Atkin–Swinnerton-Dyer congruence.** For s ∈ {3,4} the single-term tower drops to v_p(Δ_r) ≤ r in the ordinary case (and to ⌊3r/2⌋ in the supersingular case) and is replaced by a three-term Tate-twisted Atkin–Swinnerton-Dyer-type recurrence [11]. We verified by exact integer arithmetic (working modulo p^{2r+2}, hence with zero floating-point error) that for s ∈ {3,4}, every prime p ∈ {5,7,11,13,17,19,23}, m ∈ {1,2,−1}, n ∈ {1,2} and the tested depths (r ≤ 4 for p ∈ {5,7}, r ≤ 3 otherwise; Δ_0 := 0),

Δ_r(n,m,s) − p·a_p(E_s)·Δ_{r−1}(n,m,s) + p³·Δ_{r−2}(n,m,s) ≡ 0 (mod p^{2r−1}),

where a_p(E_s) is the trace of Frobenius of E_s and is independent of m, n. All 192 checks pass (108 in the original sweep plus 84 in an independent replay filling the omitted ranges); this is a **verified exact-arithmetic finding on the tested grid, conjectural for all depths r ≥ 3**, while the depth r = 2 case admits a complete elementary proof via carry-threshold isolation: only the unique digit k₁* = (p−1)/s (integral iff p ≡ 1 mod s) jumps across the carry boundary and multiplies Δ_1/p by 4^{−(p−1)/s} C(2(p−1)/s, (p−1)/s) ≡ a_p(E_s) (mod p), with a_p(E_s) = 0 exactly when p ≡ −1 mod s. Negative controls confirm the test is discriminating: the signed lift a_7 ≡ +3 (mod 7) (equal to the true a_7(E_3) = −4 modulo 7) fails at depths r = 3,4, and the wrong sign −p³ in the recurrence fails at p = 5. At s = 6 the Jacobian of W² = u⁶−1 splits as E_3(+1) × E_3(−1) and the degree-4 Frobenius hits v_7 = 7 at r = 4, p = 7, where each single factor fails (5 and 4).

**Falsified generalizations.** Three natural extensions fail, and the failures are exact. **(i)** The two-term Dwork ratio v_{m,s}(np) ≡ a_p·v_{m,s}(n) (mod p²) is false: at s = 3, m = 1, p = 5 one has v(5n)/v(n) mod 25 = [16,11,16,11] for n = 1,2,3,4. **(ii)** The single-binomial families C(dk,k) for d = 3,4 admit no nonzero base: an exhaustive scan of all c ∈ ℤ/125ℤ with (n,m) ∈ {1,2}×{0,1} leaves the unique survivor c = 0; the root cause is that v_p(C(dk,k)) has carry-cancellation gaps and lacks the Euler reflection symmetry. **(iii)** Replacing C_k by the four Ramanujan–Sato elliptic periods a_k^{(α)} = (α)_k(1−α)_k/(1)_k² · γ_α^k for α ∈ {1/2,1/3,1/4,1/6} (bases c = −γ_α ∈ {−16,−27,−64,−432}) yields a universal p^{2r} wall exactly for s ≤ d_α ∈ {2,3,4,6}, with a sharp cliff to p¹ at s = d_α+1; the stronger p^{3r} at m = 1, s = d_α is falsified at α = 1/4, n = 2 (valuation drops from 3 at n = 1 to 2 at n = 2).

**Four independent symmetry locks and zero-moduli rigidity.** The p^{3r} tower of Theorem B is the intersection of four logically independent locks, and breaking any one yields a distinct classified regime:

| Lock | Exact role | Breaking only this lock |
|---|---|---|
| p ≥ 5 | 2, 3 ∈ ℤ_p^× make the half-block sums Σ_{j=1}^{(p−1)/2} j^{−2} ≡ 0 (mod p) | p = 3: half-block sum is 1 ≢ 0, exponent drops to p^{2r} or less |
| c = −4 | creates the discriminant S = 1+4z and the reflection gauge | any other c ∈ ℚ^× breaks the involution; exponent drops to p^r |
| s ≤ 2 | keeps C_s at genus 0 and the carry floor ⌊sk/p⌋ = 0 on 1 ≤ k ≤ (p−1)/2 | s ∈ {3,4}: genus 1, single-term drops and locks into the three-term congruence mod p^{2r−1}; s ≥ 5: genus ≥ 2 hyperelliptic |
| Algebraic C(2k,k) | algebraic genus-0 period (1−4t)^{−1/2} supplies the extra harmonic lift p^{2r} → p^{3r} | the four Ramanujan–Sato elliptic periods keep the carry wall but cap universally at p^{2r} |

The passing locus is an isolated, zero-moduli cliff: there is no continuous or p-adic deformation family of p^{3r} supercongruences around (c = −4, s ∈ {1,2}) besides the degenerate c = 0. Quantitatively, at p = 5 the set of rational bases passing the full tower through depth R is exactly the union of the 5^{R+2}-neighborhoods of the allowed bases (derived exactly: for s = 1,2 the classes c ≡ 0, −4 mod 5^{R+2}, and c ≡ 0 only for s ≥ 3), so for any fixed experimental depth there are infinitely many false positives even when all m, n at p = 5 are tested, while one prime and two signed parameter choices already suffice for necessity in the rational theorem.

## 6. Machine-checked verification and reproducibility

**Exact computational grid.** An exhaustive grid over nine primes 5 ≤ p ≤ 31, every integer m ∈ {−3, …, 5}, steps s = 1, …, 6 and (n,r) ∈ {(1,1),(1,2),(1,3),(2,1),(2,2)} at c = −4 gives 2,430 cases with 1,296 direct matches, all passing for s ∈ {1,2} (405 of 405 per step at p = 5) and failing beyond step 2 exactly as the classification predicts; Section 5 classifies every passing row beyond step 2. The s = 2 base survivors at p = 5, r = n = 1 in [−64, 64] are precisely {−4, 0}. The sharp exponent is witnessed by Δ = 2250 = 18·125 at p = 5, m = n = r = 1.

**Zero-axiom Lean 4.36.0 lemmas.** Two Pure-`Init` modules, `BalaSupercongruence.lean` and `HypAtiyahSutcliffe.lean`, were compiled with the pinned Lean 4.36.0 toolchain with zero warnings, zero `sorry` and no added axioms. The 14 arithmetic and 9 geometric named theorem queries behind the two main results each print "does not depend on any axioms" under `#print axioms`; a collector enumerating all declarations, including private and generated helpers, records 40 literal `[]` axiom lists in total. The lemmas include `gauge`, `generatingFunction`, `firstTower` (Δ ≡ 0 mod 125), `sharpExponent` (Δ = 125·18), `wall` (Δ ≡ 85 mod 125 at s = 3) and `deformation`. The companion hyperbolic Atiyah–Sutcliffe computations (planar four-point C3 for coplanar quadruples, with the 2,019,607-term positive lower bound for the interior case) are exact rational or interval-enclosed checks external to the kernel.

**Scope.** The full universal theorems are written, complete, computer-assisted proofs, but they have not yet been formalized end-to-end in Lean; the dependency graph from finite-sum and valuation infrastructure through the unit cancellation and Jacobsthal nodes to the final if-and-only-if is mapped out, and the present kernel checks cover the algebraic core and concrete instances. The geometric discussion of Section 5 is structural motivation supported by exact computation, not a formal proof of a general noncoplanar statement.

## 7. Basis-collapse principle, open questions and an epistemic note

**The basis-collapse principle.** Both this paper and its companion geometric certificate confront a massive alternating expression whose target property — divisibility modulo p^{3r} here, strict positivity in the coplanar four-point Atiyah–Sutcliffe case — is invisible in the raw coordinates. In both, applying an exact symmetry or incidence quotient collapses global cancellation into manifest termwise positivity or divisibility: in the arithmetic case the reflection involution together with negative-integer continuity yields termwise divisibility, and in the geometric case the geodesic-concurrence elimination and the angle ordering γ ≥ α ≥ β (which forces the Fermat–Torricelli bound a := A−1 ∈ (0,2]) yield a degree-one Handelman certificate [10]: the exact identity Q = Q_low + (2−a)R_2 with 2,019,607 strictly positive coefficients in Q_low and 16,507 in R_2, and zero negative coefficients. The precise bare statement: expanding an algebraic object in a basis that leaves the symmetry group unquotiented produces spurious destructive interference, while restricting to a canonical fundamental domain and transforming to adapted generators makes the cancellation termwise. The boundary of this principle is equally sharp: where the analogy is only methodological (for instance spherical E_8-shell shaping in rate–distortion), no algebraic operator isomorphism is claimed, and no general theorem asserts that quotienting by a finite group makes a polynomial coefficientwise positive — one must exhibit and check the representation, as the identity Q = Q_low + (2−a)R_2 does.

**Quantitative verified findings.** The following exact-arithmetic results sharpen the picture, with their epistemic status labeled.

- **(a)** The 192/192 exact CM Atkin–Swinnerton-Dyer checks (108 original plus 84 independent replay) are *verified on the tested grid and conjectural for all depths r ≥ 3*; the depth r = 2 case is *proved* elementarily by carry-threshold isolation.
- **(b)** The exact p = 5 base classification modulo 5^{R+2} through depth R is *proved*: the bases passing the full tower at p = 5 through depth R are precisely c ≡ 0, −4 (mod 5^{R+2}) for s = 1,2 and c ≡ 0 for s ≥ 3.
- **(c)** In the companion geometric problem, the unconstrained interior cyclic order admits the exact evaluation F = N_1234² − Π N_î = −237988544 < 0, demonstrating that the planar geodesic-incidence constraint is essential: no change of polynomial basis valid on the whole relaxed cone could have rescued the sign.
- **(d)** All 16,295 negative monomials of the full five-variable norm polynomial are localized strictly to degrees 19–23 in the bounded variable a (histogram 6, 12, 189, 799, 15289), and the exact rational threshold for the downward transfer recurrence is bracketed as M* ∈ [536351384/10⁸, 536351385/10⁸) = [5.36351384, 5.36351385), giving the Fermat bound a ≤ 2 a 2.68× safety margin.
- **(e)** Formalization honesty: the 14+9 named theorem queries print empty axiom lists, versus 40 total `[]`-axiom declarations including helpers; the full universal theorems are written and computer-assisted, not yet fully formalized in Lean.
- **(f)** Methodological finding: two algebraic proof defects — an incorrect step-2 weight ratio (off by a factor invisible modulo p in the tested block) and a wrong endpoint prefactor in the c = 0 case — survived the entire 2,430-case grid and were caught only by a directed symbolic self-audit of the derivation. Aggregate pass counts test consequences, not derivations.

**Four falsifiable open questions.**

1. **Local classification by four evaluations.** For fixed p ≥ 5 and s ≥ 1, conjecture that the common roots c mod p³ of the four differences at (m,n) = (0,1), (−1,1), (0,2), (1,1) are exactly the reductions of the allowed bases. Tested exact for all 28 primes 5 ≤ p ≤ 113; any extra common root disproves it.
2. **Stable next digit.** For s = 1,2, c = −4, put D_r = Δ_r/p^{3r}. Conjecture D_{r+1} ≡ D_r (mod p^r) for all admissible m, n, p, r, giving a p-adic limit. Exact tests pass at r = 1,2 on the sampled grid (324 and 162 comparisons), but the precision cannot be uniformly raised by one power; a refined test should vary n beyond 2, include p | n, and reach r = 3,4.
3. **One point off a geodesic.** For k collinear axis points plus one off-axis point, C3 reduces to G_k = P_{[k]}^{k−1} − Π_i P_{[k]\{i}} ≥ 0 in positive gap variables; conjecture G_k has nonnegative coefficients for all k ≥ 2. Verified exactly at k = 2,3,4 (supports 1, 176, 28244, zero negatives); one negative coefficient at k ≥ 5 kills the conjecture.
4. **Necessary incidence constraints.** In the free interior order, does imposing only the three outer line-concurrence equations (leaving the three rays toward the interior point independent) already force F ≥ 0? A single exact negative value with all three outer incidences satisfied and nonzero final line determinant disproves sufficiency and localizes the genuine dependency.

## References

- [1] Bala, Sequences A363985, A363986, A363988, A363990, OEIS, https://oeis.org/A363985
- [2] A. Coster, Binomial sums and hypergeometric series, J. Number Theory (1988)
- [3] R. Osburn and A. Sahu, New truncated hypergeometric series representations for π, arXiv:1201.6195 (2012)
- [4] R. Osburn, A. Sahu and A. Straub, Truncated hypergeometric representations for level four partition functions, arXiv:1612.06386 (2016)
- [5] W. Li, Lean formalization of OEIS A363985, https://github.com/VictorLiwentao/fc-palomar-proofs
- [6] DiscoCharlie, Lean proof of OEIS A363986 (m = 2), https://lefttosolve.com/p/oeis-a363986 (November 2026)
- [7] Jacobsthal ratio congruence, MathOverflow, https://mathoverflow.net/questions/26137
- [8] D. Svrtan, slides 5, 7–8 on hyperbolic Atiyah–Sutcliffe inequalities (2014), https://www.mat.univie.ac.at/~slc/s/s73vortrag/svrtan.pdf
- [9] T. Tarłowski, Atiyah–Sutcliffe challenge file Challenge.lean, https://github.com/tomasztarlowski/atiyah-sutcliffe-counterexamples
- [10] D. Handelman, Positive polynomials on compact semi-algebraic sets, Trans. Amer. Math. Soc. 300 (1988), 331–351
- [11] A. O. L. Atkin and P. Swinnerton-Dyer, Some properties of partitions, Proc. London Math. Soc. (3) 4 (1954), 84–106
