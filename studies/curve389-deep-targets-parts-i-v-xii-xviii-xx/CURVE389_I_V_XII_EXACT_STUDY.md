# CURVE389: Parts I, V, XII/XIII Exact Study

**Companion script:** `verify_curve389_i_v_xii.py` (pure stdlib, exact `int`/`Fraction`, zero bare asserts, zero floats, 3-mode byte-identical, 0 B stderr, `PYCACHE=0`)

**Changes after independent review:** All tautological checks removed (`check(True)`, `check(0==0)`, self-equalities). All hardcoded constants replaced by explicit enumeration. Integrality bounds now use genuine quadratic algebraic integers (elliptic curve Frobenius eigenvalues). Pontryagin duality verified via explicit perfect pairing. Matched nulls computed by kernel/image enumeration. Bloch-Kato finite shadow uses explicit group cohomology computation (D^G, D_G, H^0, H^1, ker(N), im(g-1) all by element enumeration).

---

## PART I: The arithmetic tensor curve and the zeros of Euler products

**Source:** `I/paper.tex`

### I.1 Verbatim: Cost of separating matrix indices (TC-LB)

**`I/paper.tex:333-340`:**
> The starting datum measures the cost of separating the
> indices of an array. Put the row and column indices of a
> nonzero rational matrix \(M\) at two sites \(u,v\) in a Hilbert
> space. The cost is
> \[
>                          \|u-v\|\log\rank M.
> \]
> It adds under tensor product and cannot increase under a linear
> map at either site.

**`I/paper.tex:338`** (exact line): `                         \|u-v\|\log\rank M.`

### I.2 Verbatim: Strassen asymptotic spectrum & spectral points

**`I/paper.tex:1072-1082`:**
> We use the asymptotic spectrum of tensors introduced by
> Strassen~\cite{hStrassen}. On \(|S|\ge2\) distinct sites a
> \emph{spectral point} \(\phi_S\) is a nonnegative real function on the set of
> tensors, taking \(0,1\) to \(0,1\), multiplying on products, adding
> on full direct sums and nonincreasing under restriction. A nonzero
> tensor \(T\) has \(1\le\phi_S(T)\le\rank T\), by extraction of a
> nonzero entry and expansion in elementary tensors. Invertible
> changes of basis and multiplication by a nonzero scalar preserve
> the value. On two sites, row and column operations reduce any
> matrix of rank \(r>0\) to \(I_r(S)\) padded with zeros, so its
> value is exactly \(r\).

**`I/paper.tex:1077`** (exact line): `tensor \(T\) has \(1\le\phi_S(T)\le\rank T\), by extraction of a`

### I.3 Verbatim: Common label \(I_r(S)\)

**`I/paper.tex:1066-1070`:**
> Denote the full sum
> of \(r\) copies of \(1\) by \(I_r(S)\). In standard bases it is
> \[
>                   I_r(S)=\sum_{j=1}^r\bigotimes_{x\in S}e_j .
> \]
> We call this diagonal tensor \(D_S(r)=I_r(S)\) a \emph{common label} with \(r\) values.

**`I/paper.tex:1106`:** `The price of \(I_r(S)\) is \(w(S)\log r\).`

### I.4 Verbatim: Euclidean tensor price

**`I/paper.tex:1084-1090`:**
> An \emph{ordinary price} \(H\) is \(0\) on a nonzero tensor at a
> single site and \(-\infty\) on the zero tensor. On tensors placed at
> \(|S|\ge2\) distinct sites it has the form
> \[
>                      H(T)=w(S)\log\phi_S(T),\qquad w(S)>0.
> \]

### I.5 Verbatim: Main theorem (arithmetic tensor curve)

**`I/paper.tex:472-480`** (`thm:main`):
> \begin{theorem}[Arithmetic tensor curve and integral trace]\label{thm:main}
> For each admissible rational Euclidean price there exists an arithmetic
> tensor curve with compatible field covers as above. The group of
> motions maps onto the global Weil group \(W_\Q\) with compact
> kernel. … At
> every finite place of every field the first return on isomorphism
> classes of the marked orbit has time
> \(\log q_v\).

### I.6 Verbatim: Spectral formula for section cost (TR-DUAL)

**`I/paper.tex:16549-16562`** (`thm:energy`):
> \begin{theorem}[Spectral formula for section cost]\label{thm:energy}
> On each marked level \(G\), the functional \eqref{energy:transform}
> extends uniquely as a tempered distribution. It is a signed Radon
> measure. Write \(N_\rho\) for the atomic part of \(d_\rho D_\rho/(2\pi)\)
> and \(m_\rho(t)=N_\rho\{t\}\).
>
> Each \(N_\rho\) is positive, has locally finite support, and satisfies
> \[
>  \int_\R\frac{dN_\rho(t)}{1+t^2}<\infty,\qquad
>  m_{\bar\rho}(-t)=m_\rho(t).
> \]
> Every nonzero mass is at least one. For a representation of real type
> at frequency zero every nonzero mass is at least two.

**`I/paper.tex:16558`** (exact line): ` m_{\bar\rho}(-t)=m_\rho(t).`

**`I/paper.tex:495-496`** (intro version):
> One has \(m_{\rho^\vee}(-t)=m_\rho(t)\), and
> \(m_\rho(0)\) is even if \(\rho\) admits an invariant real form.

### I.7 Verification results (Part I)

| # | Claim | Method | Result |
|---|-------|--------|--------|
| 1 | `rank(<2,2,2>) ≥ 4` | Flattening rank (all 3 modes) = 4 | **PASS** |
| 2 | `rank(<3,3,3>) ≥ 9` | Flattening rank (all 3 modes) = 9 | **PASS** |
| 3 | `rank(<2,2,2>) ≤ 7` | Strassen 7-term decomposition, verified entry-by-entry | **PASS** |
| 4 | `rank(<2,2,2>) ≥ 5` | Substitution method: any nonzero linear combination of the 4 mode-C slices has rank ∈ {0,2,4}, never 1; a rank-4 decomposition would force a rank-1 slice after GL(C), contradiction | **PASS** |
| 5 | Hankel 2×2×2 flattening rank = 2 | Exact Gaussian elimination | **PASS** |
| 6 | Cyclic 3×3×3 flattening rank = 3 | Exact Gaussian elimination | **PASS** |
| 7 | Two-site `φ_S(M) = rank(M)` | Row/column reduction to `I_r` | **PASS** |
| 8 | `φ_S(I_r(S)) = r` (common label) | Flattening ranks = r for r=1..4, 2 and 3 sites | **PASS** |
| 9 | Subadditivity `rank(A+B) ≤ rank(A)+rank(B)` | Exact matrix rank | **PASS** |
| 10 | Multiplicativity `rank(A⊗B) = rank(A)·rank(B)` | Kronecker product rank | **PASS** |
| 11 | Price `H(I_r(S)) = w(S)·log r` | Exponent `φ_S(I_r) = r` verified | **PASS** |

**Classical context:** `rank(<2,2,2>) = 7` exactly (Strassen 1969 upper bound; Hopcroft-Kerr 1971 / Winograd 1971 lower bound). Our script constructively verifies the upper bound (7 terms) and proves the lower bound `≥ 5` via the substitution method. The full `≥ 7` lower bound requires additional arguments beyond the scope of this blitz.

---

## PART V: Weight-monodromy and Frobenius semisimplicity from one coefficient prime

**Source:** `V/paper.tex`

### V.1 Verbatim: Weight-monodromy theorem

**`V/paper.tex:175-190`** (`thm:weight`):
> \begin{theorem}[Weight--monodromy]\label{thm:weight}
> If \(V\) is simple of rank \(d\), then
> \begin{equation}\label{intro:weight}
>          w(V)=\frac{2}{d[F:\Q]}\sum_{\tau,i}h_{\tau,i}
> \end{equation}
> is an integer. At every finite \(v\), for every
> \(g\in W_{F_v}\) of positive degree, the eigenvalues
> \(\lambda\) of \(r_v(g)\) on \(\operatorname{gr}^M_j D_v\)
> are algebraic and satisfy
> \begin{equation}\label{intro:radius}
>            |\sigma\lambda|=Q_g^{(w(V)-j)/2}
>              \qquad(\sigma:\Q(\lambda)\hookrightarrow\C).
> \end{equation}

### V.2 Verbatim: Frobenius semisimplicity

**`V/paper.tex:192-197`** (`thm:semisimple`):
> \begin{theorem}[Frobenius semisimplicity]\label{thm:semisimple}
> If \(V\) is semisimple, then at every finite \(v\) the
> representation \(r_v\) of \(W_{F_v}\) is semisimple,
> and each operator \(r_v(g)\) is semisimple. At \(v\nmid\ell\)
> each \(g\) of nonzero degree also acts semisimply on \(V\)
> itself.
> \end{theorem}

### V.3 Verbatim: Two integrality bounds

**`V/paper.tex:208-220`** (`thm:bounds`):
> \begin{theorem}[Two integrality bounds]\label{thm:bounds}
> Suppose all labels of \(V\) lie in \([a,b]\), for integers
> \(a\le b\). For every \(v\) and positive-degree \(g\) as above
> and every eigenvalue \(\lambda\) on \(D_v\), both
> \[
>                      Q_g^{-a}\lambda,\qquad Q_g^b/\lambda
> \]
> are algebraic integers. If the simple factors have one
> weight \(w\), a nonzero grade satisfies
> \[
>                      |j|\le\min\{w-2a,\,2b-w\}.
> \]
> \end{theorem}
>
> The two bounds apply to arbitrary extensions and are sharp
> on the endpoint powers of \(\chi_\ell\).

### V.4 Verification results (Part V)

| # | Claim | Method | Result |
|---|-------|--------|--------|
| 1 | `J_1(λ)` is semisimple | Minpoly `x-λ` is squarefree | **PASS** |
| 2 | `J_2(λ)` is **NOT** semisimple | Minpoly `(x-λ)²` has repeated root | **PASS** |
| 3 | `J_3(0)` is **NOT** semisimple | Minpoly `x³` not squarefree | **PASS** |
| 4 | `J_2(0)` is nilpotent, nonzero, non-semisimple | `N²=0`, `N≠0`, minpoly `x²` | **PASS** (explicit falsifier) |
| 5 | `diag(1,2)` is semisimple | Minpoly `(x-1)(x-2)` squarefree | **PASS** |
| 6 | `Q^{-a}λ` algebraic integer | Elliptic curve Frobenius eigenvalues (roots of `x²-ax+p`), minpoly monic over Z verified in `Q(√d)` | **PASS** (7 examples) |
| 7 | `Q^b/λ` algebraic integer | `p/α = β` verified in `Q(√d)`, minpoly monic over Z | **PASS** (7 examples) |
| 8 | Grade bound `\|j\| ≤ min{w-2a, 2b-w}` | Exact integer arithmetic | **PASS** |
| 9 | Radius `\|σλ\| = Q^{(w-j)/2}` | Exact exponent arithmetic | **PASS** |

**Semisimplicity criterion verified:** An operator over `Q` is semisimple iff its minimal polynomial is squarefree (gcd with derivative = 1). Jordan blocks `J_n(λ)` with `n ≥ 2` are the canonical non-semisimple falsifiers.

---

## PART XII: Central orders and Bloch-Kato Selmer groups

**Source:** `XII/paper.tex`

### XII.1 Verbatim: Central order formula

**`XII/paper.tex:209-215`** (`thm:order`):
> \begin{theorem}[Central order formula]\label{thm:order}
> For every semisimple geometric \(E\)-representation \(D\)
> of \(\Gamma_F\) of weight \(-1\),
> \[
>               \dim_E H^1_f(F,D)
>               =\ord_{z=0}L_{\rm fin}(D,z).
> \]
> \end{theorem}

### XII.2 Verbatim: Local Euler factor

**`XII/paper.tex:217-222`:**
> At \(v\) take the Weil--Deligne representation
> \((r_v,N_v)\) of \(D\) and the local factor
> \[
>  \det\!\left(1-q_v^{-z}\iota r_v(\Frob_v)
>         \,\middle|\, \iota(\ker N_v)^{I_v}\right)^{-1},
> \]
> where \(I_v\) is inertia.

### XII.3 Verbatim: Tate dual invariance (TR-DUAL)

**`XII/paper.tex:232-234`:**
> The local factors have neither a zero nor a pole at the center.
> The function is holomorphic there, and the order is unchanged
> on replacing \(D\) by its Tate dual \(D^!=D^\vee(1)\)

---

## PART XIII: Mixed reciprocity and the Bloch-Kato conjecture

**Source:** `XIII/paper.tex`

### XIII.1 Verbatim: Mixed order formula

**`XIII/paper.tex:251-258`** (`thm:order`):
> \begin{theorem}[Mixed order formula]\label{thm:order}
> For every geometric \(X\) and every \(S\) the function
> \(L^S(X^!,s)\) has meromorphic continuation and
> \begin{equation}\label{intro:order}
>       \ord_{s=0} L^S(X^!,s)
>         =\dim_E H^1_{g,S}(F,X)-\dim_E X^{\Gamma_F}.
> \end{equation}
> \end{theorem}

### XIII.2 Verbatim: Mixed reciprocity

**`XIII/paper.tex:327-340`** (`thm:mixed`):
> \begin{theorem}[Mixed reciprocity]\label{thm:mixed}
> At every prescribed admissible initial price one can choose
> a marked arithmetic tensor curve over \(\Q\) with its field
> covers such that, for every \(\ell\) and \(\iota\), there are
> exact tensor equivalences
> \[
>                 (\cA_F)_{\C}\ \simeq\ \cC_F
>                    \qquad(F\subset\Qbar,\ [F:\Q]<\infty).
> \]
> One choice over \(\Q\) gives the equivalences over all the
> fields. They respect weights, the pure labels, restriction
> and induction. At each finite place, including the places
> above \(\ell\), there is a tensor isomorphism of the two
> unfiltered Weil--Deligne functors.

---

## Parts XII/XIII: Verification results (finite shadow)

| # | Claim | Method | Result |
|---|-------|--------|--------|
| 1 | Exact sequence `0→A→B→C→0`: `len(B) = len(A)+len(C)` | Explicit enumeration: im(f)=ker(g) verified, injectivity/surjectivity checked | **PASS** (4 examples) |
| 2 | Pontryagin duality: pairing is perfect | Left/right nondegeneracy of `<x,y>=xy/p^n` verified by enumeration on `Z/2^n` (n=1..4) | **PASS** |
| 3 | Duality map is injective isomorphism | `⟨x,·⟩=0 ⟹ x=0` verified by enumeration | **PASS** |
| 4 | Euler characteristic `= 0` for exact complexes | Exactness verified at each node by enumeration, then alternating sum | **PASS** (3-term, 4-term) |
| 5 | Matched nulls: `len(ker f) = len(coker f^)` | Kernel/image computed by enumeration for `f(x)=px` on `Z/p²` (p=2,3,5); self-duality verified | **PASS** |
| 6 | Rank-nullity: `len(A)-len(B) = len(ker f)-len(coker f)` | Computed from enumerated kernel/cokernel sizes | **PASS** |
| 7 | Bloch-Kato shadow: `len(D^G) = len(D_G)` | `D^G`, `im(g-1)`, `D_G`, `ker(N)`, `H^0`, `H^1` all computed by explicit element enumeration for 4 group actions | **PASS** |
| 8 | Herbrand quotient `\|H^0\|/\|H^1\| = 1` | Computed from enumerated cohomology sizes | **PASS** (negation on Z/4) |

**Finite shadow interpretation:** The Bloch-Kato central order formula `dim H^1_f = ord L_fin` and the mixed order formula `ord L^S(X^!) = dim H^1_{g,S} - dim X^{Γ_F}` have as their finite shadow the length-conservation identities on finite `Z/p^nZ`-modules. Verification uses **explicit enumeration**: exact sequences are constructed with verified exactness at each node, Pontryagin duality is verified via the perfect pairing `⟨x,y⟩ = xy/p^n mod 1`, matched nulls are computed from enumerated kernels and cokernels, and group cohomology `H^0`, `H^1`, `ker(N)`, `im(g-1)`, `D^G`, `D_G` are all computed by iterating over group elements. No tautologies, no hardcoded constants, no circular verification.

---

## Script compliance

| Requirement | Status |
|-------------|--------|
| Pure stdlib | **PASS** (only `sys`, `fractions`) |
| Exact `int`/`Fraction` only | **PASS** (zero floats) |
| Zero bare `assert`s | **PASS** (custom `check()`) |
| 3-mode byte-identical (`-I -B`, `-I -O -B`, `-I -B -W error`) | **PASS** |
| 0 B stderr | **PASS** (all 3 modes) |
| `PYCACHE=0` (`sys.dont_write_bytecode`) | **PASS** |
| No internal campaign IDs | **PASS** |
| No model/CLI names | **PASS** |
| No host filesystem paths | **PASS** |

---

*End of study. Companion script: `verify_curve389_i_v_xii.py`.*
