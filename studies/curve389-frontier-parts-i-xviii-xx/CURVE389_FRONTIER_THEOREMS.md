# Arithmetic tensor curve · What survives in finite rank?

**The short answer.** Part I imposes a simultaneous factorization inequality on **one pair of maps for all slices**. Its separate height theorem limits the precision available for an exponential saving on tensor powers. These give different tests. In Part XVIII the total height uses a calibrated metric, whereas the signed crossing count is zero. In Part XX the arithmetic information enters through the embedded positive height filtration. The entire graph over every finite field has the point counts of affine space.

| Question | Result proved here | What the data leave undetermined |
|---|---|---|
| How small can a common intermediate space be? | For a family of $m$ slices the exact cost is $d-\lfloor d/t\rfloor$. All matrix substitutions together see only $\lceil d/2\rceil$. | Separate rank tests miss the common-map constraint. |
| How much precision buys exponential rank savings? | For a rational matrix the attainable positive rates form an explicit open box. Its total supremum over active places is $h-\frac12\log r+\frac1r\log(\Delta/V)$. | One-power savings and savings tending to zero per copy both fail. |
| What does the point contribute? | With $m$ known squared speeds, $m$ energy moments are sharp. The minimum field degree for recovery from one share in the three-dimensional Euclidean model is three. | Even the complete determinant pencil misses the marked weights. |
| Can local counts certify a pole? | Two smooth quartic graphs agree modulo any prescribed finite list of primes, have identical counts over **all** finite fields and agree pointwise through any prescribed height. Their shifted zetas differ by a simple pole at $3/4$. | Finite data alone cannot certify the cuspidal interpretation. |

**Reading convention.** The upstream source is `openai/math` at `a2bbc6fd79ca59f967fa6599169d1e688ca75185`. TeX paths below are relative to `preprints/The-arithmetic-tensor-curve-December-30-2026/`. Line numbers are one-based and inclusive. Fenced TeX is verbatim. The supplied operator index was used to locate passages. Its classifications have no evidentiary role. The upstream `README.md:5-9` cautions that some unformalized results may have issues.

**Scope.** “Manuscript” reports a statement or a dependency in that text. “Finite theorem” and the counterexamples are proved below from their stated hypotheses. These derivations make no bibliographic priority claim. The verifier checks exact witnesses, including the rational inequalities underlying limiting arguments. No finite loop certifies analytic continuation, a limiting rate or a global correspondence. The proofs supply those arguments where claimed independently.

## 1 · Part I and the Guide

### 1.1 Three different bounds in the source

**Fixed sites.** A site collects its legs before a restriction acts. A full direct sum makes the summand visible at every site (`I/paper.tex:1054-1070`). For a rational matrix this gives the following cost.

`I/paper.tex:333-347`

```tex
The starting datum measures the cost of separating the
indices of an array. Put the row and column indices of a
nonzero rational matrix \(M\) at two sites \(u,v\) in a Hilbert
space. The cost is
\[
                         \|u-v\|\log\rank M.
\]
It adds under tensor product and cannot increase under a linear
map at either site. A \emph{Euclidean tensor price} extends
these rules to arrays on any finite number of sites, with the
cost scaling linearly under dilation. On a fixed placement of
positive width it is a positive multiple of the logarithm of
a function that adds on full direct sums and multiplies on
tensor products, as in Strassen's asymptotic spectrum
\cite{hStrassen}.
```

`I/paper.tex:1072-1082`

```tex
We use the asymptotic spectrum of tensors introduced by
Strassen~\cite{hStrassen}. On \(|S|\ge2\) distinct sites a
\emph{spectral point} \(\phi_S\) is a nonnegative real function on the set of
tensors, taking \(0,1\) to \(0,1\), multiplying on products, adding
on full direct sums and nonincreasing under restriction. A nonzero
tensor \(T\) has \(1\le\phi_S(T)\le\rank T\), by extraction of a
nonzero entry and expansion in elementary tensors. Invertible
changes of basis and multiplication by a nonzero scalar preserve
the value. On two sites, row and column operations reduce any
matrix of rank \(r>0\) to \(I_r(S)\) padded with zeros, so its
value is exactly \(r\).
```

At two or more distinct sites $H=w(S)\log\phi_S$ with $w>0$. A single occupied site costs zero on nonzero input and the zero tensor costs $-\infty$ (`I/paper.tex:1084-1094`). Euclidean placement also requires positive dilation homogeneity (`I/paper.tex:1117-1131`). In particular the complexity lower bound is
$$
\operatorname{rank}_{\rm tensor} T\ \ge\ \phi_S(T)=\exp(H(T)/w(S)).
$$
The right side equals matrix rank at two sites. There is no fixed positive rank growth for arbitrary tensors. A pure tensor already saturates the lower endpoint. This is a lower bound on rank for a given price.

**Arithmetic precision.** The Guide identifies the inequality used for compatible evaluations.

`guide/guide.tex:221-231`

```tex
Following Rodgers~\cite{Rodgers2026} we define \emph{admissibility}
by a test at \(2\). Admissible prices exist and extend to \(F\). Fix sites and an \(F\)-tensor \(T\ne0\).
Suppose that for arbitrarily large \(k\), at each place \(v\) in a finite set \(S\)
an \(F\)-tensor approximates \(T^{\otimes k}\) to relative error \(\le\ee^{-ka_v}\)
and saves at least \(k\delta\) in price, with \(\delta,a_v>0\) fixed.
Then \(\sum_{v\in S}[F_v:\Q_{v|\Q}]a_v/[F:\Q]\le h(T)\)
for the logarithmic projective height (Euclidean at infinity, sup elsewhere)
(\mbox{\jump{../I/paper.pdf}{theorem.2.2}{I, Theorem~2.2}{15}}).

\topicword{The curve.}
This bound gives bundles with compatible evaluations at all places.
```

`I/paper.tex:1149-1160`

```tex
\begin{definition}\label{price:admissible}
For an integer array \(D\) let \(R_aD\) be its array of centered
residues modulo \(2^a\). A rational Euclidean price \(\tau\) is
\emph{admissible} if on each placement of positive width \(w\), with
\(\phi=\exp(\tau/w)\),
\begin{equation}\label{price:dyadic}
 a\ge2,\quad 0<\|R_aD\|_2<2^{a-1}
       \quad\Longrightarrow\quad \phi(R_aD)\le4a\,\phi(D).
\end{equation}
The norm is that of the whole array. Either choice at a tie gives
the same test.
\end{definition}
```

`I/paper.tex:1173-1197`

```tex
\begin{theorem}[Prescribed prices]\label{thm:price}
Admissible prices exist. Every rational Euclidean price admits an
ordinary extension \(H\) to \(\Qbar\). The extensions form one
\(\Gal(\Qbar/\Q)\)-orbit and are homogeneous.

For an extension of an admissible price the following holds over
every number field \(F\). Fix a placement, a nonzero \(F\)-tensor \(T\),
a finite set \(V\) of places of \(F\) and positive numbers \(\delta,a_v\)
for \(v\in V\). Suppose that for arbitrarily large positive integers
\(k\) there are, simultaneously for all \(v\in V\), \(F\)-tensors
\(D_{v,k}\) of the format of \(T^k\) with
\begin{equation}\label{price:tests}
 H(D_{v,k})\le k(H(T)-\delta),\qquad
 \ell_v(T^k-D_{v,k})\le k(\ell_v(T)-a_v).
\end{equation}
Then
\begin{equation}\label{price:height-sum}
                         \sum_{v\in V} n_v a_v\le h(T).
\end{equation}
Conversely the implication \eqref{price:tests}--\eqref{price:height-sum}
for rational tensors with \(V=\{2\}\) implies admissibility.

Every ordinary extension of a rational Euclidean price gives
equal prices to congruent placements of the same tensor.
\end{theorem}
```

Here $n_v=[F_v:\mathbb Q_{v|\mathbb Q}]/[F:\mathbb Q]$, $\ell_v$ is log sup norm at finite places and log Euclidean norm at infinite ones, $\ell_v(0)=-\infty$, $h=\sum n_v\ell_v$. The product formula removes a common scalar. All powers regroup at the **same** sites (`I/paper.tex:1162-1171`). Keep the extension, placement, nonzero tensor, finite set of places and all positive rates fixed. The powers form an unbounded common sequence. The $F$-approximants can differ by place (`I/paper.tex:1199-1204`). The converse concerns rational tests at $2$.

The useful contrapositive is that excess weighted precision forces **some** place to miss the requested saving for every sufficiently large common power. In particular, at positive width, given successful precision tests and $\sum n_va_v>h$, for every fixed $\delta>0$ eventually
$$
\max_v\operatorname{rank}_{\rm tensor}D_{v,k}>
\exp\big(k(H(T)-\delta)/w\big).
$$
This converts price to a rank lower bound. The obstructing place may depend on the power. A zero approximant has relative error one. A single site, a pure target or an empty set of places cannot give a nontrivial positive saving experiment. Existence of admissible prices in the manuscript uses a prior arithmetic product formula (`I/paper.tex:1206-1238,31821-31824`). The general implication deals with unbounded denominators and Galois conjugates (`I/paper.tex:1327-1342`). The dyadic converse amplifies a failed test by summing selected words (`I/paper.tex:1515-1531`).

**The actual rank bound.** Part I calls the following implication on the entire generic category the *rank bound* (`I/paper.tex:6060-6063`). The text gives a vector-space calculation before the theorem for the chosen arithmetic.

`I/paper.tex:2595-2601`

```tex
For rational matrices $S,T$ and linear maps between finite-dimensional
vector spaces we have
\[
 B(S\otimes 1_X)A=T\otimes g
 \quad\Longrightarrow\quad
 \rank(T)\,\rank(g)\le \rank(S)\,\dim X.
\]
```

`I/paper.tex:3177-3197`

```tex
\begin{theorem}[One arithmetic for the prescribed price]\label{thm:arithmetic}
Let $\tau$ be an admissible Euclidean price on rational tensors
and take the geometric price $H_*$ and local laws of
Theorem~\ref{thm:local}. Prescribe any countable family of
elliptic curves over $\Q$. There exists a full trimmed arithmetic
with the following properties.
\begin{enumerate}
\item For rational arrays $S,T$ with the same spectators, $T\ne0$,
write $m\times n$ and $a\times b$ for their respective slice sizes.
For generic arrows $A:Y^{\oplus b}\to X^{\oplus n}$,
$B:X^{\oplus m}\to Z^{\oplus a}$ and
$g:Y\to Z$, one has
\[
 B(S_i\otimes1_X)A=T_i\otimes g\quad(\text{all }i)
 \qquad\Longrightarrow\qquad
 e^{H_*(T)}|\operatorname{im}g|\le e^{H_*(S)}|X| .
\]
This holds on arbitrary objects, including subquotients of
products, in both orientations (in $\cC$ and in $\cC^{\mathrm{op}}$).
There is a tensor price on such arrays
of arrows extending $\tau$ on rational Euclidean placements.
```

The two endpoints are at distance one (`I/paper.tex:3161-3165`). The same $A,B,g$ must work for every slice. The spectators retain their placements. The vertical bars denote the generic rank in that arithmetic, which can be real (`I/paper.tex:355-359`). If $S\ne0$ this demands
$$
|X|\ \ge\ e^{H_*(T)-H_*(S)}|\operatorname{im}g|.
$$
For $S=0$, $T\ne0$ forces $g=0$. For $g=0$ the test alone gives no positive cost. The opposite category and subquotients matter because a fixed additive error on a whole object can overwhelm the rank of a small piece (`I/paper.tex:857-867,5871-5898`). The quotient reformulation at `I/paper.tex:5980-6005` stacks the blocks, kills the relations $M_j-t_jW$ and realizes the image by a quotient. The finite theorem below retains the common maps.

**Where this is used.** The Guide moves from compatible evaluations to coordinate rings and the stack quotient (`guide/guide.tex:230-249`). In Part I the intermediate local prices have nonnegative gaps $H_*+\lambda\ell_v-P_\lambda$ whose summed expectations are bounded by $\lambda h$ (`I/paper.tex:1948-1972`). The existence assertion for the marked curve and first returns is at `I/paper.tex:472-483`. The local shtuka analogy concerns divisors of modification and Frobenius translates (`I/paper.tex:820-841`). The Guide leaves the local comparison open (`guide/guide.tex:260`). Part I expressly withholds both recovery of section degrees from the quotient alone and algebraicity of the stack (`I/paper.tex:26477-26482`). **NO_FORCED_LINK** from these estimates to an identification with an absolute shtuka.

A further distinct lower bound concerns **atomic multiplicities**. The positive atomic part, reflection, minimum mass one and real-type minimum two at zero occur in `I/paper.tex:16549-16573`. Integrality uses ranks on arbitrarily many independent copies (`I/paper.tex:17939-17956`, `guide/guide.tex:411-418`). If every falling factorial of $k\ge0$ is nonnegative, $k$ is integral since otherwise the product of length $\lfloor k\rfloor+2$ is negative. At the exceptional zero frequency the test uses half the mass. Any cutoff $j$ misses $k=j-1/2$. The Hilbert-space multiplicity statement in `II/paper.tex:178-198` is additional input.

### 1.2 Finite theorem · Exact joint cost and the gap in matrix tests

Work over any field, including $\mathbb Q$ and every $\mathbb F_p$. Rank means dimension of the image. Invertible row and column operations reduce a matrix to a padded identity by successive nonzero pivots. This proves multiplicativity on Kronecker products, additivity on block diagonals and factorization through a space of dimension $x$ exactly when the rank is at most $x$. Hence for a single nonzero $S$ the least $x=\dim X$ allowing $B(S\otimes I_x)A=T\otimes g$ is
$$
\left\lceil\frac{\operatorname{rank}T\operatorname{rank}g}{\operatorname{rank}S}\right\rceil .
$$
Indeed the middle map has rank $x\operatorname{rank}S$. For $S=\operatorname{diag}(1,1,0)$ and $T=g=I_3$, five copies suffice by selecting nine of the ten active coordinates. Four copies fail.

With common maps, for every tuple of equally shaped rectangular matrices $C_i$ one has
$$
\operatorname{rank}\left(\sum C_i\otimes T_i\right)\operatorname{rank}g
\le x\operatorname{rank}\left(\sum C_i\otimes S_i\right).
\tag{1}
$$
Tensor the maps with identities on the extra indices and sum. This covers scalar combinations and arbitrary matrix sizes.

**Exact gap.** Let $m,n,q\ge1$, take $S_i=\operatorname{diag}(E_{ii},1)$ with $E_{ii}$ the $m$-square coordinate projector, $T_i=\alpha_i I_n$, $g=I_q$, and at least one $\alpha_i\ne0$. Put $d=nq$ and $t=\#\{0,\alpha_1,\ldots,\alpha_m\}$ in the ground field. Then
$$
x_{\rm common}=d-\lfloor d/t\rfloor,\qquad x_{\rm all\ (1)}=\lceil d/2\rceil .
\tag{2}
$$

*Proof.* Block the maps at the $m+1$ source coordinates. Their block products $U_i,W$ have ranks at most $x$ and satisfy $U_i+W=\alpha_i I_d$. Conversely factor any such products through $x$ coordinates and stack the factors. For every distinct label $a$ including zero, $\dim\ker(W-aI)\ge d-x$. These kernels form a direct sum, as can be seen by applying the product of all other linear factors to a relation. Thus $t(d-x)\le d$. Distribute the $d$ diagonal entries of $W$ as evenly as possible among the $t$ labels. This attains the bound.

For (1) put $C_0=-\sum_{i>0}C_i$, $\alpha_0=0$. Factor $C_i=P_iQ_i$ through its rank, concatenate $P_i$ horizontally and $Q_i$ vertically to obtain $P,Q$. Then $PQ=0$ and
$$
2\operatorname{rank}\sum_i\alpha_i C_i
\le 2\min(\operatorname{rank}P,\operatorname{rank}Q)
\le \operatorname{rank}P+\operatorname{rank}Q
\le \sum_{i\ge0}\operatorname{rank}C_i.
$$
The weighted sum factors through $P$ and $Q$ with a block scalar between them. The last sum is exactly the source rank in (1). One nonzero $C_i$ with $\alpha_i\ne0$ attains the factor two. This proves (2).

For $m=d=2$, $(\alpha_1,\alpha_2)=(1,-1)$ the true cost is two and every test (1) allows one in odd characteristic and over $\mathbb Q$. In characteristic two the labels coalesce and the optimum drops to one. This is minimal in $m,d$ for this family. With separate maps the two active source coordinates of each slice suffice at $x=1$. Even scalar slices $S_1=S_2=1$, $T_1=1,T_2=0$, $g=1$ work separately but cannot work jointly, by subtraction. Two slices are necessary for this distinction.

**Exact tensor rank versus a cut.** For any nontrivial bipartition, flattening rank satisfies the fixed-site spectral axioms by the matrix rules above. It is bounded by the number of pure summands. More generally every normalized spectral point lies between one and tensor rank on nonzero input, since one can extract a scalar and obtain a sum of $r$ pure tensors by restriction of the common label $I_r$. That label attains equality across every cut. Without nonzero input $\phi(0)=0$. Without sitewise action the global map $M\mapsto M_{11}I_2$ raises the rank of $E_{11}$. Addition on an ordinary sum fails already for $1+(-1)$.

For the three-leg tensor $W_{ijk}=[i+j+k=1]$ with binary indices, all cut ranks are two and exact tensor rank is three over every field. Its two slices are the exchange matrix and $E_{11}$ in one-based matrix notation. Every combination with nonzero exchange coefficient has nonzero determinant. A two-term decomposition would span that slice plane by two independent rank-one matrices, but it has only one rank-one direction. The three entries give the matching upper bound. This format is minimal since a one-dimensional leg reduces to a matrix. The coefficient of $z$ in $(e_0+ze_1)^{\otimes3}-e_0^{\otimes3}$ is $W$, so the formal degeneration after division by $z$ costs at most two. A nonzero cut minor rules out one. This concerns formal border rank, without any topology on finite field points. A fixed cut need not give a compatible price on all placements.

### 1.3 Finite theorem · Exact approximation ranks and a sharper matrix height bound

Let $M$ be a nonzero rational matrix. Scale it to a primitive integral matrix, so its entries have gcd one. This preserves relative errors if each approximant is scaled by the same power. Write $r=\operatorname{rank}M$, $B=\sum M_{ij}^2$, $h=\frac12\log B$. Define $\Delta$ as the positive gcd of its $r$-minors and $V^2$ as their sum of squares. Let $\lambda_1,\ldots,\lambda_r>0$ be the positive eigenvalues of $M^tM$ with repetitions. At $p$ let $e_{pi}$ be the exponents in a local diagonal reduction to powers of $p$, ignoring zero entries of the diagonal.

**Finite tests at power $k$.** Index $N=r^k$ words $w$ of length $k$ on $r$ letters. Set $e_p(w)=\sum_{j=1}^k e_{p,w_j}$ and $\lambda(w)=\prod_{j=1}^k\lambda_{w_j}$.

* For $m\ge1$, the least rational rank consistent with entrywise error divisible by $p^m$ in the local ring is exactly $\#\{w:e_p(w)<m\}$. At $m=1$ this is the rank of the reduced matrix over $\mathbb F_p$.
* For rank at most $d$, the infimum of squared Euclidean error over rational approximants is the sum of the smallest $N-d$ values $\lambda(w)$ when $0\le d\le N$. It is a minimum over the reals. No rational attainment at a tied error threshold is presumed.

*Proof.* Work over fractions with denominators prime to $p$. A nonzero entry of least valuation divides every entry locally. Move it to the corner, divide out its unit by a row operation, clear the row and column, then repeat on the remaining block. All transformations and inverses are locally integral and rational. Each maximal minor after a change is a local linear combination of the old ones by determinant expansion, in both directions. Thus $\sum_i e_{pi}=v_p(\Delta)$. Tensoring the reductions diagonalizes the power locally. Keep the diagonal entries of exponent below $m$. Conversely compress any approximant to those same rows and columns and divide each row by its diagonal power. The result reduces to the identity modulo $p$, forcing at least that rank. In particular comparing determinants alone loses information. In the absolute local test modulo $p^2$, $\operatorname{diag}(1,p^2)$ needs rank one and $\operatorname{diag}(p,p)$ needs two despite identical determinant. The verifier enumerates every residue matrix and outer product of size two modulo $4$ and $9$.

For the real test a symmetric Gram matrix has an orthonormal eigenbasis. Indeed maximize the Rayleigh quotient on the unit sphere, vary in each perpendicular direction to obtain an eigenvector, and induct on its invariant orthogonal complement. The corresponding positive directions have orthogonal images of squared lengths $\lambda_i$. Their tensor products give the asserted products. On the $N$-dimensional support an approximant of rank at most $d$ kills an $(N-d)$-space. The target energy there is a sum of $\lambda(w)$ with weights in $[0,1]$ adding to $N-d$, the diagonal of its orthogonal projection. This costs at least the sum of the smallest values, attained by keeping the largest $d$. Approximate the two factors of a real rank factorization by rational matrices for the infimum. Finally $\sum\lambda_i=B$ by trace and $\prod\lambda_i=V^2$ by taking the coefficient of $z^r$ in $\det(I+zM^tM)$. Expansion selects the principal $r$-minors and expansion of each product minor sums squared minors of $M$ by multilinearity, with repeated indices vanishing.

**A sharp one-power inequality.** Let local approximants of ranks $d_p\le N$ achieve moduli $p^{m_p}$ at finitely many primes. Let $E$ denote the squared error of a rank $d<N$ approximant at infinity, taking $d=0,E=B^k$ in its absence. Write $l=kr^{k-1}$. Then
$$
\prod_p p^{2m_p(N-d_p)}
\ \le\ \Delta^{2l}\ \le\ V^{2l}
\ \le\ (B^k/d)^d\big(E/(N-d)\big)^{N-d}
$$
with the first parenthesis contributing one at $d=0$. At least $N-d_p$ word exponents are at least $m_p$ and their sum over **all** words is $l\,v_p(\Delta)$. This gives the first inequality. The second follows since each nonzero minor is a multiple of $\Delta$. The product of the $\lambda(w)$ is $V^{2l}$. Apply arithmetic-geometric means separately to the largest $d$ and the remaining $N-d$, using the two sum bounds $B^k$ and $E$. At $k=1$, $M=\left(\begin{smallmatrix}1&1\\1&-1\end{smallmatrix}\right)$, the all-ones rank-one approximant modulo two and no infinity test give equality throughout at four. This is an integer or rational inequality after clearing denominators.

**Exact rate region.** Use a fixed positive distance $w_0$ between two sites. For a nonempty finite set of places of $\mathbb Q$ and positive prescribed rates $a_v$, allow a common saving $\delta>0$ chosen independently of $k$. Then the two inequalities of `I/paper.tex:1185-1186` hold for arbitrarily large common powers **if and only if**
$$
0<a_v<c_v\quad(v\text{ selected}),\qquad
c_p=\frac{v_p(\Delta)}{r}\log p,\qquad
c_\infty=\frac12\left(\log B-\log r-\frac1r\sum_i\log\lambda_i\right).
\tag{3}
$$
In the forward construction all sufficiently large powers work. The formulas give a test for existence of **some** fixed positive saving. The finite tests above handle a specified saving by setting $d=\lfloor r^k\exp(-k\delta/w_0)\rfloor$ with the stated rational endpoint caveat.

*Proof of sufficiency.* Price saving means rank at most $N\exp(-\eta k)$ for $\eta=\delta/w_0>0$. Under uniform choice of words, any fixed deviation of a letter average from its mean has exponentially small one-sided tail. For example, for centered values $b_i$ and $\epsilon>0$, the fraction above $\epsilon$ is bounded by
$$
\left(e^{-t\epsilon}r^{-1}\sum_i e^{tb_i}\right)^k
$$
by summing exponential weights. The base is one at $t=0$ with negative derivative, so is less than one for small positive $t$. Use $-b_i$ for the lower tail.

At $p$ keep words with $e_p(w)<\lceil ka_p/\log p\rceil$, strictly below the required real threshold before rounding. At infinity put $\mu=r^{-1}\sum\log\lambda_i$. Keep words with $\log\lambda(w)>k(\mu+\epsilon)$, where $\log r+\mu+\epsilon<\log B-2a_\infty$. The omitted energy is at most $N e^{k(\mu+\epsilon)}$, with strict slack for rational approximation. Both retained counts are exponentially small fractions. Take the minimum positive saving over the chosen places.

*Necessity, including equality.* A positive $c_p$ implies the exponents vary since one is zero by primitivity. A positive $c_\infty$ likewise requires nonconstant $\log\lambda_i$ by arithmetic versus geometric means. For constant data all exponents at that finite place are zero or all archimedean squared lengths coincide. Respectively the whole rank is required, or the relative squared error is at least $1-d/N$. This excludes every positive rate there.

For nonconstant data use words of a single frequency vector $z$ near the uniform vector. With integer letter counts $kz_i$, their number is $\exp(k\,\mathcal H(z)+O_r(\log(k+1)))$, where $\mathcal H(z)=-\sum z_i\log z_i$. This follows from the multinomial formula by bounding $\sum_{j\le n}\log j$ between the two adjacent integrals of $\log x$. Round a fixed interior $z$ to counts summing to $k$ with errors bounded by one. The frequency vectors converge and strict inequalities persist.

At a finite place tilt the uniform vector slightly toward a smaller exponent so that $\sum z_i e_{pi}$ is below its uniform mean while $\mathcal H(z)>\log r-\eta$. At rate at least $c_p$ all these words are required, too many. At infinity transfer a little probability from a smaller to a larger $\log\lambda_i$. Entropy has zero directional derivative at the uniform vector and the linear term increases strictly. Thus one can arrange both
$$
\mathcal H(z)>\log r-\eta,\qquad
\mathcal H(z)+\sum_i z_i\log\lambda_i>\log r+\mu.
$$
Even deleting $d\le N e^{-\eta k}$ words leaves at least half this type for large $k$. Their energy exceeds $\exp(k(\log r+\mu))$, already the allowed error squared at $c_\infty$. The optimal-error test proves necessity for **all** approximants, including nondiagonal ones. This proves (3).

All $c_v$ are nonnegative and only finitely many are positive. Summing the endpoints gives
$$
\sum_v c_v=h-\tfrac12\log r+\tfrac1r\log(\Delta/V)\ \le\ h-\tfrac12\log r.
\tag{4}
$$
This is the exact supremum over active places, with zero for no active places. The inequality is tight for a square invertible matrix since $\Delta=V$. For rows $(1,0,0),(0,2,2)$ one gets $(B,\Delta,V^2)=(9,2,8)$, a strict loss. The argument also works on a chosen flattening with an actual exponential cut-rank saving. A saving in a different spectral functional does not supply that hypothesis.

**Nonvacuity with two places.** Take $M=\operatorname{diag}(1,2)$, $10\mid k$. A word of weight $j$ contributes $2^j$. At $2$ retain $j<2k/5$ and at infinity retain $j>3k/5$. By symmetry the ranks agree and are bounded by
$$
(5/3)^k(3/2)^{2k/5}<2^k
$$
by weighting the low tail with $(2/3)^j$ and using $5^{10}<2^{14}3^6$. This is a fixed exponential saving. The modulus is $2^{2k/5}$ and the squared Euclidean error is at most $2^{11k/5}<5^k$ since $2^{11}<5^5$. Thus positive rates $(2/5)\log 2$ and $(\log5-(11/5)\log2)/2$ coexist. At $k=10$ both ranks are $176$ out of $1024$, modulus $16$, squared error $1\,180\,409$. This realizes the two-site hypotheses for any price with the specified matrix normalization.

### 1.4 Sharp failures and a dyadic improvement

`I/paper.tex:1031-1043`

```tex
Taking centered residues entry by entry can raise the rank
of an integer matrix. For instance, modulo \(16\) we have
\[
 \begin{pmatrix}1&4\\4&16\end{pmatrix}
       \equiv \begin{pmatrix}1&4\\4&0\end{pmatrix}.
\]
The matrix on the right has rank two over \(\Q\) and Euclidean
norm \(\sqrt{33}<8\). With its row and column indices a unit
distance apart it costs \(\log 2\). Yet it agrees to four binary
digits with a matrix of rank one, hence of price zero. Taking tensor powers
of this pair gives no further precision. In the \(k\)-th powers
the entries using the bottom right corner once and the top left
corner \(k-1\) times still differ by \(16\).
```

Write $T$ for the right-hand matrix, $D$ for the left and $E=T-D=-16E_{22}$. Already $16^2>33$, so a one-power version of the height bound fails. For **every** $k$, $D'_k=T^{\otimes k}-E^{\otimes k}$ achieves precision $4k$ binary digits at rank $2^k-1$. Indeed $T=U\operatorname{diag}(1,-16)U^t$ for the unimodular $U=((1,4)^t,e_2)$, and exactly the all-second word is removed. The positive rank loss has vanishing price saving per copy. These two failures are minimal in matrix rank since dropping rank one leaves only the zero approximant. Over $\mathbb F_2$ both displayed matrices have rank one. Centering in the integers and reducing over a field measure different things.

**A whole-array estimate.** For integral $D$ of rank $s$ and any integral $T\equiv D\bmod 2^a$ of rank $r>0$, let $L=\|T\|_2^2$. Each nonzero $r$-minor of $T$ has determinant divisible by $2^{a\max(0,r-s)}$, by expanding columns and observing that more than $s$ columns from $D$ are dependent. The squared determinant is at most $(L/r)^r$ by the Gram eigenvalue product and arithmetic-geometric means. Hence
$$
2^{2a\max(0,r-s)}\le (L/r)^r,\qquad
L<2^{2a-2}\ \Longrightarrow\ (4r)^r<2^{2as},\quad r<as.
$$
This matrix estimate strengthens the $4a$ factor **on this domain only**. It needs neither centering nor $a\ge2$ for the determinant argument. At $a=1$ the strict positive shortness interval contains no integral array. At a tie the norm fails shortness.

**Dimension-minimal loss of the $4a$ bound when shortness is removed.** Use residues in $[-2^{a-1},2^{a-1})$. For $a=6$, $D_{ij}=ij$ with $1\le i,j\le25$ has rank one. Its centered matrix has squared norm $217145$ and determinant $-52\cdot64^{24}$, so $25>24$. The verifier performs exact elimination.

To fail with $r\le24$ would require $as\le5$. If $s=1$, every row is an integral multiple of a primitive integral row, by division by the gcd and Bézout. Modulo $2^a$ pair multipliers $x$ and $-x$, excluding zero and $2^{a-1}$. Their centered rows sum to $-2^a$ times the mask of ties, which depends only on $v_2(x)$ since a tie means $v_2(xD'_j)=a-1$ for the primitive row $D'$. The self-opposite nonzero multiplier gives a multiple of such a mask. There are at most $a$ masks. Hence $r\le 2^{a-1}-1+a\le4a$ for $2\le a\le5$. The only remaining case is $a=s=2$. The integral row lattice has a basis of two generators. To see this, lift the positive generator of the image at a nonzero coordinate and repeat on its kernel, whose rank drops by one. There are at most $4^2-1$ nonzero row residues. This excludes a violation and proves minimality for the specified tie rule. None of these nulls contradicts admissibility.

## 2 · Part XVIII

### 2.1 The calibration, the motion and the meaning of flow

`XVIII/paper.tex:201-209`

```tex
Let \(J\) be an elliptic curve over \(\Q\) without complex
multiplication and let \(E=J(\Q)\otimes_{\Z}\C\)
be its point space, of dimension \(r\).
Let \(S\) be the bilinear N\'eron--Tate pairing with
\(S(P,P)=2\widehat h_{[0]}(P)\), and put
\(\|x\|^2=S(x,\bar x)\). We vary the coefficients of the
local Euler polynomials holomorphically in a parameter \(u\) in the unit disc.
Measure \(s\) from the classical center \(1\). At \(u=0\) the
continued product over all primes is \(L(0,s)=L(J/\Q,1+s)\).
```

`XVIII/paper.tex:219-239`

```tex
\begin{theorem}[The point and the branches of the zero]\label{intro:point}
There is an endomorphism \(D_1\) of \(E\) defined over \(\R\),
skew for \(S\), with simple eigenvalues
\(\lambda_1,\ldots,\lambda_r\).
The Euler factors of \(J\) can be varied at good primes
so that the zeros of \(L(u,s)\) near the origin, counted
with multiplicity, are exactly
\[
                           s_j(u)=u\lambda_j .
\]
On one marked surface the degree-one classes for these
branches map isometrically onto the respective eigenlines
\(E_j\subset E\) by pullback at zero and the inverse of
the calibrated point map. The branch classes of \(P\in J(\Q)\)
add at \(u=0\) to its positive Kummer class. Their images
\(P_j\) are the orthogonal projections of \(P\), and
\[
                  \sum_{j=1}^r\|P_j\|^2=2\widehat h_{[0]}(P).
\]
For every nontorsion \(P\), each term is strictly positive.
\end{theorem}
```

`XVIII/paper.tex:341-346`

```tex
Our use of \emph{spectral flow} keeps track of the spaces
all along the motion. For \(-iuD_1\) on the moving part,
the signed crossing number of Atiyah, Patodi and Singer
\cite[\S7]{mAPS} is zero from \(-b\) to \(b\). Opposite
crossings cancel in that number, whereas their two
contributions to the height add.
```

**Hypothesis audit.** $J$ is non-CM over $\mathbb Q$. $E$ denotes its complex point space. Torsion dies in $E$. The classical argument is $1+s$. The local family is holomorphic for $|u|<1$ and real $u$ gives imaginary displacements. Rank zero gives no central branches and rank one is stationary (`XVIII/paper.tex:250-253`). The height is for $L=\mathcal O_J([0])$. Its polarization is
$S(P,Q)=\widehat h_L(P+Q)-\widehat h_L(P)-\widehat h_L(Q)$, extended complex bilinearly. With the ordered Tate dual in the second slot the cup trace is $iS$, $\Gamma=i\omega=-S$, and the positive metric is $S(x,\bar y)$ (`XVIII/paper.tex:5410-5438,5449-5485`). Complex conjugation is essential.

* The point map uses the harmonic regulator (`XIV/paper.tex:247-268`), the Kummer comparison and finiteness of the Tate-Shafarevich group (`XVIII/paper.tex:5441-5447`, `XIV/paper.tex:24900-24914,24934-24944,25992-25995`). The last input is cited separately there. The Guide warns that doubling extension maps could preserve every finite operator and quadruple squared lengths without calibration (`guide/guide.tex:1261-1286`). Numerical BSD enters the absolute leading coefficient at `XVIII/paper.tex:446-455,6194-6197`.
* The original labels and critical line, disjoint node discs, small slopes and the dual multiset condition enter simultaneous Euler interpolation (`XVIII/paper.tex:605-638,2178-2236,5664-5675`). The branch isometry and the comparison of the **sum** with the rational extension are separate conclusions (`XVIII/paper.tex:5683-5710,5735-5749`). Individual summands can be complex. With the chosen summable motion, the adjusted active completions have infinite order for $0<|u|<1$ (`XVIII/paper.tex:2824-2840,2885-2890`). On the elliptic plane no adjustment is needed. Its moving completion fails the finite-order condition for an ordinary cuspidal function in Part XX.
* Orthogonality suffices for the sum. For simultaneous strict positivity on rational points and, for $r\ge3$, injectivity of any one normalized share on rational lines, the paper chooses the entries above the diagonal of a real skew matrix algebraically independent over a countable field containing the point and pairing data (`XVIII/paper.tex:5516-5569`). Simplicity alone does not supply this. See also `guide/guide.tex:1327-1363`.

### 2.2 Finite theorem · Conservation, residues and a sharp moment count

Let $S$ be a positive definite symmetric form on a finite-dimensional real space and let $D$ be real with $D^tS=-SD$. Extend the metric by $S(x,\bar y)$. For a real mark $x$ write $h_S(x)=S(x,x)/2$. The self-adjoint observable is $-iD$. For each distinct eigenvalue $\beta$ of $A=-D^2$ let $Q_\beta$ project orthogonally onto its eigenspace and $c_\beta=S(Q_\beta x,Q_\beta x)$. Then
$$
\begin{aligned}
\sum_j\|P_jx\|^2&=\sum_\beta c_\beta=2h_S(x),\\
S(x,(sI-uD)^{-1}x)&=\sum_\beta \frac{s\,c_\beta}{s^2+\beta u^2},\\
\|D^k x\|^2&=\sum_\beta c_\beta\beta^k\qquad (k\ge0).
\end{aligned}
\tag{5}
$$
The $P_j$ are the complex velocity eigenspace projections. Interpret $0^0=1$ and the stationary fraction as $c_0/s$. The middle equality is a rational identity with bilinear $S$. For simple spectrum these are the individual branches of $\det(sI-uD)$. At $u=0$ they retain the labels of $D$ even though their locations coincide.

*Proof.* $S(y,Ay)=S(Dy,Dy)\ge0$. The orthonormal eigenbasis argument above in the $S$-metric gives the $Q_\beta$ and nonnegative $\beta$. Each space is $D$-stable. On the zero space $D=0$, while on a positive block $D/\sqrt\beta$ is an isometric quarter turn. Starting with a unit vector and its rotated partner and repeating on the orthogonal complement gives rotation planes. The conjugate projections are
$$
P_{\pm}=\tfrac12(I\mp iD/\sqrt\beta)Q_\beta .
$$
They are orthogonal idempotents, have velocities $\pm i\sqrt\beta$ and each gives $c_\beta/2$ on a real mark. On the block the inverse is $(sI+uD)/(s^2+\beta u^2)$ and $S(y,Dy)=0$. Repeated rotation gives the last line of (5). For $u\ne0$ the two residues are $c_\beta/2$ each, with zero weight interpreted as a removable pole. All coalesce to a total residue $2h_S(x)$ at $u=0$. On the moving subspace the slopes of $-iuD$ have opposite signs with equal multiplicities. Their signed crossing number is zero. No simplicity assumption is required for the block statement.

**Sharp recovery.** For $m$ known distinct squared speeds the first $m$ moments, starting at order zero, determine the $c_\beta$. Apply their linear functional on polynomials to each Lagrange basis polynomial. For every $m\ge2$ take one stationary axis and planes of speeds $j=1,\ldots,m-1$ in the identity metric. Put $\beta_j=j^2$ including zero and $w_j=1/\prod_{i\ne j}(\beta_j-\beta_i)$. Mark the first coordinate in each block by $1\pm w_j/4$, with the others zero. These are positive rationals and the differences of the squared coordinates are $w_j$. The leading coefficient in Lagrange interpolation of $z^k$ gives $\sum w_j\beta_j^k=0$ for $k<m-1$ and $1$ for $k=m-1$. Thus even with identical spectra and full support, one fewer moment fails.

### 2.3 Grounded metrized path and minimal failures

On a connected graph with positive edge lengths $\ell_e$, ground one vertex and use the incidence matrix $B_0$ with that column removed. Its energy matrix is $S=B_0^t\operatorname{diag}(1/\ell_e)B_0$. Vanishing edge differences force a constant potential and grounding forces zero, so $S$ is positive definite. For a charge $b$ with balancing charge at the root, $x=S^{-1}b$ satisfies $2h_S(x)=b^tx$. This is a graph energy with a chosen normalization.

On the path $0,1,2,3$ grounded at zero choose lengths $1,1/4,1/9$. Then
$$
U=\begin{pmatrix}1&0&0\\-2&2&0\\0&-3&3\end{pmatrix},\quad
S=U^tU,\quad b=e_3,\quad x=(1,5/4,49/36)^t,\quad Ux=(1,1/2,1/3)^t .
$$
Let $J_a y=e_a\times y$ and $D=U^{-1}J_a U$. The chosen skew motion is extra data on the same graph. Both cases have $\det(sI-uD)=s(s^2+u^2)$.

| Axis in edge coordinates | Stationary | $+i$ | $-i$ | Sum |
|---|---:|---:|---:|---:|
| $e_1$ | $1$ | $13/72$ | $13/72$ | $49/36$ |
| $e_2$ | $1/4$ | $5/9$ | $5/9$ | $49/36$ |

Three is the least dimension for such redistribution at fixed norm and fixed simple spectrum. In dimension one all mass is stationary and in dimension two the conjugate shares are halves. Taking the mark along an axis in dimension three kills both moving shares despite simple spectrum.

**Two independent failures.** Keep $x=e_1$. In the Euclidean plane the unit rotation gives $1/2,1/2$. Replace it by
$D=\left(\begin{smallmatrix}0&-2\\1/2&0\end{smallmatrix}\right)$, so $D^2=-I$ still holds but $-iD$ has lost self-adjointness. The algebraic eigenprojections $(I\mp iD)/2$ now give $5/16$ each, totaling $5/8$ instead of one. Keep skewness in $S=\operatorname{diag}(1,-1)$ with $D=\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)$. Its two real eigencomponents $(1,\pm1)^t/2$ are null, with sum of quadratic values zero and original value one. Indefinite skewness permits real slopes and nonorthogonal null lines. A single eigenspace has identity projection, so dimension two is minimal for these additivity failures. Positivity of every nonzero norm can already fail in dimension one with $S=(-1)$.

### 2.4 Finite theorem · A sharp field-degree threshold for recovering a rational line

For rational $S,D$ as above with positive dimension and simple spectrum, every rational nonzero mark hits every eigenline exactly when the characteristic polynomial is irreducible over $\mathbb Q$. Indeed the cyclic span of a mark has dimension equal to the number of supported eigenvalues by interpolation. Its least annihilating polynomial divides the characteristic polynomial by diagonalization and polynomial division. Irreducibility forces full support. Conversely a proper nonconstant rational factor gives a nonzero proper kernel of that factor in $D$, with a rational vector by elimination. Odd rank above one necessarily has a zero axis.

Moreover, for **any** rational nonzero $S$-skew $D$ with positive rational $S$, the rational Cayley transform $C=(I-D)(I+D)^{-1}$ is an isometry commuting with every velocity projector. This follows by expanding $(I\pm D)^tS(I\pm D)$, and $I+D$ is invertible since the spectrum is imaginary. For rational $x$ with $Dx\ne0$, $Cx$ lies on a different line. Proportionality would give $Cx=\pm x$ by isometry, forcing $Dx=0$ or $x=0$. Even all energies together fail rational line recovery.

**A degree-three construction.** In dimension three with $S=I$ let
$$
A=\begin{pmatrix}0&1&0\\1&0&1\\0&1&1\end{pmatrix},\quad
f(X)=X^3-X^2-2X+1,\quad
v=(1,t,t^2-1)^t,\quad Dy=v\times y,
$$
where $t$ is any root of $f$. This is the characteristic polynomial of $A$, irreducible by the rational root test. All roots are real by symmetry and distinct in characteristic zero. The three conjugate vectors are eigenvectors of $A$, hence orthogonal. Rational rescaling makes $D$ arbitrarily small without changing any share.

For nonzero rational $x$ put $q=x^tx$ and $c=(v^tx)^2/(v^tv)$. The stationary weight is $c$ and both moving weights are $b=(q-c)/2$. Each conjugate of $c$ is positive by rational independence of $1,t,t^2-1$. The three conjugates sum to $q$ by orthogonality. Thus $0<c<q$ and the field traces of **both** $c$ and $b$ equal $q$. One labeled raw weight gives $q$, then $c$, then $v^tx$ up to sign, which determines $x$ up to sign. A labeled fraction gives $c/q$. Equality of fractions for $x,y$ implies $(v^tx/v^ty)^2=q(x)/q(y)\in\mathbb Q$. The ratio is rational because the degree of any subfield divides three by multiplication of basis dimensions. Independence now gives the same rational line.

No nonzero three-dimensional skew matrix over a real number field of degree at most two can do this. Its axis coordinates belong to that field and have a rational linear dependence, giving a nonzero rational mark with zero stationary weight. Even injectivity fails separately. Reflect a rational mark across the rational plane spanned by the rational coefficient vectors of the axis in a field basis, extending to a rational plane if necessary. This rational orthogonal reflection fixes the axis. A vector having components both in and perpendicular to that plane changes line without changing shares. Thus degree three is minimal for either property in this model.

The certificate represents $t$ by $A$ in the rational algebra $\mathbb Q[A]$. The inverse of $1+t+2t^2=v^tv$ is $(4-t^2)/7$. For $x=(1,2,3)^t$, seven times the matrix for $c$ is
$\left(\begin{smallmatrix}11&19&23\\19&34&42\\23&42&53\end{smallmatrix}\right)$.
Its trace divided by seven is $14$. The verifier checks the entire polarized trace matrix. **NO_FORCED_LINK** to the existence of a calibrated arithmetic point map or moving Euler product.

## 3 · Part XX

### 3.1 Which point count carries the information?

`XX/paper.tex:200-204`

```tex
The hypersurface is a graph. As an abstract scheme it is
affine space over \(\Z\). The information lies in its
embedding and in the choice of the positive orthant.
There is even a Zariski dense set of its positive integral
points which contributes none of the poles we shall use.
```

`XX/paper.tex:206-235`

```tex
\begin{theorem}[Cuspidal zeros from an unweighted count]\label{intro:count}
For each integer \(N\ge1\) there is a smooth quartic
hypersurface \(S\) over \(\Z\), isomorphic over \(\Z\)
to affine space, and there are integers \(D>0,\ b\ge2\)
with the following property. Count all positive integral
points of \(S\) with height \(H(z)=\max_i z_i\).
Then the shifted height zeta function
\[
          Z_S(D+s)=\sum_{z\in S(\Z)_{>0}} H(z)^{-D-s}
\]
continues meromorphically to \(\Re s>1/2\). It has a
simple pole at \(b+1\). Its other poles in this half-plane
are given as follows.

List the centered unitary cuspidal representations of
\(\GL_r(\A_\Q)\), \(1\le r\le N\), in an order
\((\pi_j)_{j\ge1}\) specified by the construction.
Each isomorphism class occurs once. For each zero
\(1/2+iy\) of the completed standard function of \(\pi_j\),
include the two poles
\begin{equation}\label{intro:two}
            \frac12+\frac1{4j}+i(y+1),
       \qquad
            \frac12+\frac1{4j}-i(y+1).
\end{equation}
Count zeros with multiplicity and add the orders at
coincident poles. The poles on each line determine the
representation and its individual zeros with multiplicities.
The line \(\Re s=1/2\) is a natural boundary.
\end{theorem}
```

The centering is triviality on positive real central scalars with finite components one. An arbitrary unitary norm twist translates ordinates by $-t$ and the completion includes the conductor power, gamma factor and **all** finite factors (`XX/paper.tex:237-247`). The real shift has **only the plus sign**. The supplied index's two-sided real shift and its proposal to check actual poles on a finite Dirichlet polynomial would both give incorrect tests. The Guide distinguishes the finite-field curve identity (`guide/guide.tex:187-197`) from the positive integral count (`guide/guide.tex:1750-1780`).

`XX/paper.tex:406-423`

```tex
Write \(x=(m,y,u_1,v_1,\ldots,u_P,v_P)\) for a vector
of \(k\) coordinates. With two further coordinates \(t,w\)
the equation of the hypersurface is
\begin{equation}\label{graph:quartic}
 w=1-\sum_\ell Q_\ell(m,y)^2
     -\sum_{h=1}^{P}(u_h+v_h-m-1)^2
     +(t-1)\bigg(t-\sum_{i=1}^{k} x_i^3\bigg).
\end{equation}
The integral polynomials \(Q_\ell\), of degree at most
two, will recognize the strings we mean to count.
At \(t=1\) positivity of \(w\) forces all the equations
\(Q_\ell=0\) and gives \(m\) choices for each pair.
This test for vanishing goes back to Putnam
\cite[\S 2, proof of Theorem~1]{graphPutnam}.
Jones, Sato, Wada and Wiens
\cite[p.~450, (4)]{graphJSWW} use it with a sum of squares.
At \(t\ge2\) the same positivity bounds each cube by \(t\).
We will choose \(P\) only after constructing the \(Q_\ell\).
```

`XX/paper.tex:546-559`

```tex
\begin{theorem}[An integral quartic graph]\label{graph:count}
Under the hypotheses of Lemma~\ref{graph:strings} there is
a quartic hypersurface \(S\) over \(\Z\), isomorphic to
affine space over \(\Z\), with Zariski dense positive integral
points. Put \(H(z)=\max_i z_i\) on these points. For some
integers \(D,b\), \(b\ge2\), in a right half-plane
\begin{equation}\label{graph:decomposition}
 Z_S(D+s)=\zeta(s-b)+\sum_{m\ge1}c_m m^{-s}+E(s),
 \qquad Z_S(z)=\sum_{\xi\in S(\Z)_{>0}} H(\xi)^{-z},
\end{equation}
where \(E\) is holomorphic on \(\Re s>1-A\). The same
construction works for every sufficiently large choice of
the number \(P\) of supplementary pairs below.
\end{theorem}
```

**Unconditional once the polynomials are given.** Projection forgetting $w$ is a polynomial isomorphism over every base ring, since $w$ occurs monically and linearly. The derivative in $w$ is one. The coefficient of $tx_i^3$ is $-1$ and all other terms have total degree at most four. Over the positive integers at $t=1$, a positive $w$ forces a nonnegative integer sum of squares below one. Each pair then has $m$ splittings. At $t\ge2$, $w\ge1$ forces $(t-1)(t-\sum x_i^3)\ge0$. Over finite fields there is no corresponding positivity gate. For instance $1^2+2^2=0$ in $\mathbb F_5$.

**Conditional compilation of a sequence.** The input at `XX/paper.tex:425-466` is one accuracy $A\ge2$ for a real sequence $c_m$. It requires a fixed-dimensional sum over an integer box of power-bounded size, with finite-valued semialgebraic summand over real algebraic numbers, divided by $m^d$ up to $O(m^{-A})$. The stronger class $\Lambda$ requires such sums to every integer accuracy, with data allowed to vary. The paper separates positive and negative counts, complements the negative set in a full box, and adds a tagged reserve. Tarski elimination, fixed-length base-$m$ operations, bits and digit complements aim to give unique witnesses bounded by $m$ (`XX/paper.tex:469-543`). Mere existence of witnesses would overcount.

For all large $m$ the promised size is $m^{d+b}+m^dc_m+O(m^{d-A})+1$ with $d\ge A$ and $b\ge2$. Setting $D=d+P$, $k=1+\dim y+2P$, the $t=1$ contribution at exact height $m$ divided by $m^D$ is $m^b+c_m+O(m^{-A})+m^{-d}$. The reserve contributes $m^{-d}$. At $t\ge2$ the cumulative count through $R$ is at most $R^{1+k/3}$ by the cube bound. The strict margin $1+k/3-D<1-A$ gives normal convergence of this tail for $\Re s>1-A$ by a geometric sum on dyadic boxes. Each extra pair improves the margin by $1/3$. Small exceptional heights add an entire finite sum. For fixed positive $x$ all sufficiently large $t$ work, giving a Zariski dense stratum even though its series is regular there (`XX/paper.tex:561-604`). The odd-height deletion example in `XX/paper.tex:606-615` illustrates a negative residue from an unsigned count.

### 3.2 Dependency audit from cuspidal data to poles and back

The following is a dependency audit of the stated main theorem, with the upstream and analytic steps treated as claims of the manuscripts. They state the result unconditionally within their argument. The finite proofs below assume none of the global claims. There is no separate modularity hypothesis on an arbitrary quartic here. The source starts with the desired singularities (`XX/paper.tex:340-357`).

`XX/paper.tex:648-678`

```tex
\begin{proposition}[Input from the curve]\label{poles:input}
For any admissible initial tensor price there is one marked
curve on which all the following statements hold.
\begin{enumerate}[label=(\roman*)]
\item Unitary cuspidal representations \(\pi\) of \(\GL_r(\A_\Q)\) correspond
bijectively on isomorphism classes to irreducible unitary
coefficients \(P_\pi\) of dimension \(r\). At every place
the restriction of \(P_\pi\) is the full local Langlands
parameter of \(\pi\), and \(\pi\) is tempered there.
Put \(V_\pi=P_\pi^\vee\). At a spherical prime
\(V_\pi(z_p)\) has the Satake eigenvalues of \(\pi_p\).
Write \(T_p(\pi)=\tr V_\pi(z_p)\) there.
\item Centered representations in (i) correspond to the irreducibles of
\(K_\Q\) extended trivially in time. We have
\(V_{\pi\nu^{it}}\simeq e^{-itx}V_\pi\).
Thus \(T_p(\pi\nu^{it})=p^{-it}T_p(\pi)\).
\item For every unitary coefficient \(V\), use the
local parameters of \(V^\vee\) to form the finite
\(L\)-function \(L(s,V)\), gamma factor \(G(s,V)\) and conductor \(N(V)\).
Then
\[
 C(s,V)=N(V)^{s/2}G(s,V)L(s,V)
       =\epsilon(V)C(1-s,V^\vee),\qquad |\epsilon(V)|=1 .
\]
All zeros are on \(\Re s=1/2\). Each copy in \(V\) of
\(e^{iux}\) trivial on \(K_\Q\) gives poles at \(iu\)
and \(1+iu\), with no other poles. After clearing the
poles the function is entire of order at most one.
For \(V=V_\pi\) this completion is \(C(s,\pi)\).
\end{enumerate}
\end{proposition}
```

**Global input.** `XX/paper.tex:634-647,680-695` fixes an admissible price and a *single simultaneous marking*. The stated inputs are the local stabilizers in `III/paper.tex:154-171`, temperedness and the forward coefficient construction in `VII/paper.tex:191-208,242-261`, the local and global bijections in `VIII/paper.tex:206-251`, and the divisor, pole orders, order bound and functional equation in `IV/paper.tex:154-175,185-190`. These apply to the auxiliary tensor coefficients as well. A positive return lifts **arithmetic** Frobenius. Its Satake roots are read on the dual $V_\pi=P_\pi^\vee$. At ramified primes the Euler factor uses inertia invariants in the monodromy kernel with the string shift $(l-1)/2$. The conductor includes Swan terms. The local inverse roots have modulus at most one in the stated convention. The archimedean factors have real parity or angular shifts (`XX/paper.tex:698-722`). None of this equates a point permutation on the quartic with a return on $V_\pi$.

**Enumeration and uniformity.** The paper itself lists the major prerequisites at `XX/paper.tex:1148-1159`. The following line ranges are all in `XX/paper.tex`.

| Lines | Needed beyond the graph identity | Role |
|---|---|---|
| `733-769` | Recursively enumerable, repetition-free records $(j,r_j,L_j,H_j,\mathcal D_j)$ for fixed $N$. The bound $H_j$ covers $j+3$, level, conductor, archimedean size and record coordinates. | For $m\le X$, $H_j\le\log_2\log_2 X$, require uniform $\Lambda$ approximations to $u_j(m)$ in $U_j(s)=\prod_{p\nmid L_j}L_p(s,\pi_j)^{-1}$. Individual computability is weaker. |
| `1200-1219,1299-1312,2250-2274` | Closure, integration and accuracy control for signed sums, a separately cited single-fold power graph with witness bounds, variable logs and powers. | These handle even $m^{1/(4j)}$ and $(u/v)^{\pm i}$. The latter need not be rational and are outside the finite test. |
| `3038-3052,3170-3189,3360-3376,3911-3926,4713-4731` | Controlled finite Hecke tests via inverse Satake transform, level projectors, tempered Mellin charts and their realization including repeated parameters, compact smooth cutoffs. | Realize local symbols and isolate archimedean ranges with quantitative error. |
| `5017-5031,5106-5128,5232-5278,5332-5356` | Reciprocal strip bounds and prime averages using tensor coefficients, Langlands decomposition, discrete block classification, Whittaker genericity and multiplicity one, weighted Hecke approximation of the cusp projector. | Separate centered rows by nearly orthogonal prime traces and control residual and continuous spectra. |
| `5753-5767,6025-6039,6137-6148,6258-6287` | Controlled diagonal integration, cusp and box Sobolev bounds, level-dimension bound, trace class and absolute convergence. | Truncate the true cuspidal diagonal before approximating the projector. The error contains $U^{-1}+\epsilon(\log(2U))^{r-1}$ with test and level factors. The paper explicitly exempts the dimension estimate from a temperedness requirement. |
| `6550-6583,6780-6814,6819-6851,6875-6886` | Positive gap detection, weighted Hecke moments, a quantitative Gram lower bound, known total integer weight, bounded coordinates and arbitrarily precise enclosures. | The linear algebra of exact moments is finite. Finding certified gaps and approximating the correct moments are extra inputs. |
| `6904-6947,6949-6954,7025-7056,7174-7197` | Successive factorial levels and angular cutoffs, common separating primes, removal of repeated rows, polynomial selectors with increasing accuracy and division by level dimension. | Produce the enumeration and the stronger uniform estimate for coefficients. The additional Poisson application is outside this dependency path (`379-386`). |

**Encoding.** After adjoining $2^{2^{H_j}}$ the paper invokes Davis-Putnam-Robinson-Matiyasevich to obtain an integral polynomial witness set $\mathcal W$ in $q$ nonnegative coordinates. There can be infinitely many witnesses per record. With $B>2N+8$, each has weight $(2+\|z\|_\infty)^{-q-B}$, and their sum $\omega_j$ over record $j$ is positive. Counting shells gives a tail $O(M^{-B})$ past size $M$ and $\omega_j\ll 2^{-B2^{H_j}}$ (`XX/paper.tex:773-801`). Put $a_j=1/(4j)$.

`XX/paper.tex:803-810`

```tex
\begin{lemma}\label{poles:real}
The real sequence
\begin{equation}\label{poles:cm}
 c_m=\sum_{j\ge1}\omega_j m^{a_j}
                  \sum_{uv=m}u_j(u)\overline{u_j(v)}(u/v)^i
\end{equation}
admits a signed lattice sum of accuracy \(2\) at \(X=m\).
\end{lemma}
```

Swapping $u,v$ conjugates a summand. The divisor bound from local roots controls the coefficient of $\omega_j$ by $m^{2N+1}$. Keeping witnesses of norm at most $m$ puts records inside the stated uniform range. The tail, the number of tuples and the error budget for products are essential to obtain accuracy two (`XX/paper.tex:812-843`). Weights occur in the analysis only. Each integral point still counts once.

`XX/paper.tex:847-861`

```tex
Write \(U^\#(s)=\overline{U(\bar s)}\). Apply
Theorem~\ref{graph:count} to \eqref{poles:cm} with \(A=2\).
This fixes \(D,b,S\).

\begin{proposition}\label{poles:lines}
On \(\Re s>1/2\) there is an identity of meromorphic functions
\begin{equation}\label{poles:continuation}
 Z_S(D+s)=\zeta(s-b)+
   \sum_{j\ge1}\omega_j U_j(s-a_j-i)U_j^\#(s-a_j+i)+E(s).
\end{equation}
Here \(E\) is holomorphic on \(\Re s>-1\). In the indicated
half-plane the pole at \(b+1\) is simple. The remaining
poles are exactly those in Theorem~\ref{intro:count}, with
the stated multiplicities.
\end{proposition}
```

**Continuation and noncancellation.** First multiply absolutely convergent series far to the right. Then use $U_j(z)=L(z,\pi_j)^{-1}\prod_{p\mid L_j}L_p(z,\pi_j)$. On compacta to the right of $1/2$ the tail arguments eventually lie to the right of $1/2+\epsilon$ for some $\epsilon>0$. Polynomial strip bounds in $H_j$ and the rapid weights give normal convergence. All arguments have real part $>1/4$ so the stated gamma factors, conductor powers and omitted local factors are regular and nonvanishing. The only relevant inverse zero from a centered completed pole is at real part one for the trivial character, away from the other factor's poles. Distinct $j$ have disjoint lines and positive weights preserve the principal parts. These steps use the critical line and pole classification (`XX/paper.tex:863-899`).

**Information loss and recovery.** The purely algebraic map on ordinate multisets is $y\mapsto\{y+1,-y-1\}$. It identifies $y$ and $-y-2$ and doubles a zero at $y=-1$. The singleton inputs $0$ and $-2$ already collide. Adding orders is valid, while inversion pair by pair is impossible. The global recovery argument uses more.

* The translated line gives the zeros of $C(s-i,\pi)C(s+i,\pi^\vee)$ including the factors at omitted primes (`XX/paper.tex:905-917`). Evenness after pole clearing, Hadamard factorization, Stirling estimates, the Poisson kernel and its Fourier transform enter Landau's mean (`XX/paper.tex:935-1013`). It takes $T\to\infty$ over positive ordinates with multiplicities, at each fixed integer $m\ge2$. Changes of total multiplicity $o(T)$ disappear.
* At spherical $p$, $A_p=-d_p/\log p=p^i T_p(\pi)+p^{-i}T_p(\pi^\vee)$ from the paired logarithmic derivative. The limit as $\sigma\downarrow1$ of $(\sigma-1)\sum_p(\log p)p^{-\sigma-i}A_p\overline{T_p(\rho)}$ tests a centered candidate. Higher powers converge by the local bounds. The trivial summand is counted by the pole at one and Schur's lemma. The other time character $e^{-2ix}$ cannot contribute (`XX/paper.tex:1017-1073`). This step uses the tensor-coefficient divisor theorem. The authors give no finite recognition bound (`XX/paper.tex:1084-1086`).
* The natural boundary uses rank-one characters with prime conductors tending to infinity, an interval density limit after normalization by $\log p$ and $j\to\infty$ (`XX/paper.tex:1090-1146`). A finite list of pole pairs proves no such accumulation.

**NO_FORCED_LINK.** A truncation $\sum_{m\le R} b_m m^{-D-s}$ is entire because each term is an exponential in $s$. A rational evaluation at an integral argument checks that truncation only. A finite product of inverse Euler polynomials is also entire as a function of $s$. Neither supplies the two limiting inversions.

### 3.3 Finite theorem · The graph and its marked quartic fibers

For a graph as in `XX/paper.tex:406-413`,
$$
\#S(\mathbb F_{p^n})=p^{n(k+1)},\qquad
\operatorname{tr}\big(F^j\mid\mathbb Q[S(\mathbb F_{p^n})]\big)
=p^{(k+1)\gcd(n,j)}.
\tag{6}
$$
Here $F$ permutes the basis points by raising coordinates to $p$. A permutation trace counts fixed points. Common fixed elements of the $n$th and $j$th powers of Frobenius are fixed by the gcd power by Bézout, and the polynomial $X^{p^d}-X$ has $p^d$ distinct roots forming a field. Apply this to each free coordinate. Equivalently, with the extension degree varying, a one-dimensional rational operator $[p^{k+1}]$ gives the counts as power traces. Its formal counting series $\exp(\sum_{n\ge1}\#S(\mathbb F_{p^n})z^n/n)$ equals $1/(1-p^{k+1}z)$. This local variable is distinct from the height variable.

**A marked experiment.** Specialize the polynomial template to $k=1$, $P=0$, $Q_1=m^2-a$ and impose $t=1,w=1-b$. This gives
$$
f_{a,b}(X)=(X^2-a)^2-b=0.
$$
These are auxiliary cuts. They need not be the marked hypersurface of the global theorem. For odd prime $p$ put $h=(p-1)/2$, $C=h(h-1)/2$. Over all $p^2$ pairs $(a,b)$ the histogram of the number $n_1$ of **distinct** roots in $\mathbb F_p$, in order $0,1,2,3,4$, is
$$
(ph+h+C,\quad 1+h,\quad h+h^2,\quad h,\quad C).
\tag{7}
$$
In particular $\sum n_1=p^2$, $\sum n_1^2=3p^2-3p+1$, and $n_1\equiv [b=a^2]\pmod2$ by pairing $X$ and $-X$.

*Proof.* The square-root counts $g(u)$ are $0,1,2$ with frequencies $h,1,h$. A nonsquare $b$ gives zero. For $b=0$ use $g(a)$. For each nonzero square $b$ and each $a$, use $g(a+\sqrt b)+g(a-\sqrt b)$. Over all such pairs the two arguments run once through all unordered pairs of distinct field elements, since their midpoint and squared half-difference recover $a,b$. Tallying proves (7). Every higher raw moment follows by weighting bin $i$ by $i^j$.

**Extension traces.** Let $F$ act on the rational permutation space on distinct geometric roots and set $n_j=\operatorname{tr}F^j$. All roots split after two successive quadratic extensions, so the cycle lengths are $1,2,4$. Thus $n_3=n_1$, $n_2-n_1\equiv0\bmod2$, $n_4-n_2\equiv0\bmod4$ and
$$
D(z)=\det(I-zF)=(1-z)^{n_1}(1-z^2)^{(n_2-n_1)/2}(1-z^4)^{(n_4-n_2)/4}.
$$
Each cycle of length $d$ contributes $d$ to $n_j$ exactly when $d\mid j$ and gives one determinant factor $1-z^d$ by expansion. Hence
$$
-zD'(z)/D(z)=\sum_{j\ge1}n_j z^j,\qquad
\left.-zD'(z)/D(z)\right|_{z=1/2}=(8n_1+4n_2+2n_3+n_4)/15.
\tag{8}
$$

For $b=0$ there are two geometric roots unless $a=0$, when there is one. For $b=a^2\ne0$ there are three. All these singular cases split over the quadratic extension. Otherwise $n_4=4$. For square $b$ also $n_2=4$, since every base-field element is a square in the quadratic extension. For nonsquare $b$ the conjugates $a\pm\sqrt b$ have norm $a^2-b$. They are squares there exactly when this norm is a square below, by raising to $(p^2-1)/2$. The square test follows since the nonzero squares are exactly half the group and exhaust the roots of the corresponding half-power equation. Thus $n_2$ is four or zero accordingly. For each nonsquare $b$, $\sum_a\chi(a^2-b)=-1$ with $\chi$ the quadratic character extended by zero. Indeed $(a-u)(a+u)=b$ has $p-1$ solutions. This gives $h+1$ nonsquare norms and $h(h+1)$ four-cycles over the parameters.

The independent test computes $\deg\gcd(f_{a,b},X^{p^j}-X)$ by modular powering and polynomial division for $1\le j\le4$. The second polynomial is separable. This test counts even repeated roots once. The smallest odd prime already gives $(n_1,n_2,n_3,n_4)=(0,0,0,4)$ at $(3,1,2)$ in $(p,a,b)$ order, and $(1,3,1,3)$ at $(3,1,1)$. Parity for regular fibers uses the involution. Even a separable quartic can have one rational root without that symmetry, as $X^4+2X^2+X=X(X^3-X+1)$ over $\mathbb F_3$ shows.

### 3.4 Finite theorem · Smooth double covers and an independent second trace

For an additional experiment impose $t=1,w=-y^2$ on the small graph. This gives $y^2=(x^2-a)^2-1$. Use the completion given by the chart $u=1/x$, $v=y/x^2$ at infinity, adding the two points $u=0,v=\pm1$. Let $N_j$ be the count over $\mathbb F_{p^j}$ and $A(a)=p+1-N_1$. In odd characteristic the affine equation is smooth exactly for $a\ne\pm1$ by differentiation. In that case
$$
p^2+1-N_2=A(a)^2-2p
=\operatorname{tr}\left(\begin{pmatrix}0&-p\\1&A(a)\end{pmatrix}^{\!2}\right),
\tag{9}
$$
where the trace is of the squared matrix. This rational companion only models the indicated first two traces.

*Proof.* Put $z=x^2-a+y$ so that $z^{-1}=x^2-a-y$. With $Y=zx$ we get $Y^2=(z^3+2az^2+z)/2$. The transformation is bijective on $z\ne0$ by $x=Y/z$ and $y=(z-z^{-1})/2$. The cubic adds $(0,0)$ and one point at infinity, so counts agree over both fields. It is a smooth plane cubic when the three roots are distinct, as here. Its projective equation also has nonzero gradient at infinity.

Count Frobenius-stable unordered pairs of geometric cubic points with repetition. There are $N_1(N_1+1)/2+(N_2-N_1)/2$. Each pair determines a rational line, the tangent for a double point. The residual third intersection is rational, since restricting the homogeneous cubic to that line gives a degree-three divisor invariant under Frobenius. No line is a component, as the affine polynomial is irreducible over the algebraic closure by its nonsquare cubic right side, and the line at infinity is not a factor. Conversely each rational point and each of the $p+1$ rational lines through it gives a unique residual pair, including tangencies and flexes. Thus $N_1^2+N_2=2(p+1)N_1$, equivalent to (9).

**Moment and symmetry laws.** The cubic count gives
$$
A(a)=-\sum_{z\ne0}\chi(a+c_z),\qquad c_z=(z+z^{-1})/2.
$$
Changing $z$ to $-z$ shows $A(-a)=\chi(-1)A(a)$. Summing over all $a$ gives zero. For the second moment, the correlation of two translates of $\chi$ is $p-1$ at equal shifts and $-1$ otherwise. For unequal shifts complete the square and use the same difference-of-squares count as above with nonzero right side. Equality $c_z=c_w$ holds exactly for $w=z,z^{-1}$, giving $2p-4$ ordered pairs. Consequently
$$
\sum_a A(a)^2=p(2p-4)-(p-1)^2=p^2-2p-1,\qquad
\sum_{a\ne\pm1} A(a)^2=p^2-2p-3.
\tag{10}
$$
Indeed $A(\pm1)=\chi(\mp2)$ by factoring $c_z\pm1=(z\pm1)^2/(2z)$. At either singular parameter the same computation over $\mathbb F_{p^2}$ gives trace $1$, contradicting $1-2p$ from the smooth formula. The code counts directly in pairs of residues with $\theta^2$ a chosen nonsquare. The smooth trace law uses the cubic incidence argument. No use of modularity, a global zeta function or the critical line is required.

| $p$ | Fibers | $\sum n_1$ | $\sum n_1^2$ | $\sum n_1^3$ | $\sum n_1^4$ | Four-cycles | Smooth $\sum A^2$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | 9 | 9 | 19 | 45 | 115 | 2 | 0 |
| 5 | 25 | 25 | 61 | 169 | 517 | 6 | 12 |
| 7 | 49 | 49 | 127 | 373 | 1207 | 12 | 32 |
| 11 | 121 | 121 | 331 | 1021 | 3451 | 30 | 96 |
| 13 | 169 | 169 | 469 | 1465 | 5005 | 42 | 140 |
| 17 | 289 | 289 | 817 | 2593 | 8977 | 72 | 252 |
| 19 | 361 | 361 | 1027 | 3277 | 11395 | 90 | 320 |
| 23 | 529 | 529 | 1519 | 4885 | 17095 | 132 | 480 |
| 29 | 841 | 841 | 2437 | 7897 | 27805 | 210 | 780 |

The nine runs cover $2\,393$ marked fibers with $596$ four-cycles, and $127$ covers including $18$ singular controls. The last column sums over the smooth parameters alone.

### 3.5 What the three-moment argument actually recovers

`XX/paper.tex:6819-6827`

```tex
\begin{lemma}[Recovery from three moments]\label{records:moment}
Let \(v_i=(v_{ip})_{p\in P}\) be linearly independent rows
in \(\C^P\) with positive weights \(w_i\). Among such tables,
the moments
\[
       \sum_i w_i\,v_i^\alpha\overline{v_i}^{\,\beta},
       \qquad |\alpha|+|\beta|\le3 ,
\]
determine the rows and their weights up to permutation.
```

For real rows, **affine independence** suffices. Adjoin a constant coordinate. If the resulting evaluation matrix has full row rank and weights are positive, moments through degree two give the Gram form on affine functions. Its null space is precisely the functions vanishing on the rows. The quotient evaluates onto all row functions. In a basis of this quotient, write $V$ for the square evaluation matrix and $W$ for diagonal weights. The Gram matrix $G=V^tWV$ and the third-moment matrices $B_j=V^tW\operatorname{diag}(v_{ij})V$ determine $G^{-1}B_j$. These act by coordinate multiplication. Their joint eigenvalue tuples are the distinct rows. The squared norms of the indicator functions then give the weights. For complex rows use conjugate transpose and the mixed moments in the source.

The verifier takes the regular fibers of Section 3.3 grouped by $(n_1,n_1^2,n_2)$. There are at most the four types $(n_1,n_2)=(0,0),(0,4),(2,4),(4,4)$. After adjoining one, independence follows by the quadratic Vandermonde on the last three and the separate last coordinate of the first. The code verifies the multiplication and weight identities on each actual table. These are permutation data. The paper's $T_p(\pi)/r$ Hecke rows require its prime separation estimate.

The weights $(5,5)$ at $(-1/2,1/2)$ and $(2,8)$ at $(-1,1/4)$ both have moments $10,0,5/2$ through degree two and distinct cubic moments. This is minimal in the number of atoms for such ambiguity since one atom is fixed by mass and mean. Without affine independence, split $j=0,\ldots,4$ by parity, with coordinates $j/4$ and weights $\binom4j$. The fourth difference annihilates cubics so these two tables agree through degree three. Their fourth moments differ. No finite row lemma identifies an unbounded automorphic spectrum on its own.

### 3.6 Obstruction theorem · Identical finite observations, different poles

Fix **any** finite set of primes and height cutoff $R\ge1$ integral. There are two smooth degree-four graphs over $\mathbb Z$ in the precise polynomial template of `XX/paper.tex:406-415`, with the same $D,b$, such that

1. their embedded reductions agree at every selected prime, and their point counts agree over every finite extension of every prime,
2. their positive integral point sets through height $R$ coincide coordinate by coordinate,
3. the difference of their shifted height zeta functions continues to $\Re s>1/2$ with a simple pole of residue one at $3/4$. Only one graph has this pole.

This concerns the graph template, without the special cuspidal coefficient sequence. It also works for any finite prescribed moduli by taking a common multiple.

**Construction.** Put $M=2R+1$ and $L$ the product of the selected primes, with empty product one. Use $\lambda=0,L$. Take the coordinate $m$, four pairs $(a_i,b_i)$, three positive coordinates $1+e,1+r,h$, three triples $(n_j,z_j,v_j)$ and $P$ supplementary pairs. Thus $k=21+2P$. In the source graph let the first list of polynomials $Q_\ell$ consist of
$$
\begin{aligned}
&a_i+b_i-m-1,\quad r(a_i-1-[i=1]) &&(1\le i\le4),\\
&e(a_i-1)&&(2\le i\le4),\\
&e(e-1),\quad r(r-1),\quad er,\quad h-1-e(m-M),\quad \lambda e,\\
&z_j-n_j^2,\quad v_j+z_j^2-m-1,\quad(1-e)(n_j-1)&&(1\le j\le3).
\end{aligned}
$$
Here $e,r$ are the indicated coordinates minus one. The extra pairs have the ordinary supplementary equations in the second sum of squares. Every displayed polynomial is integral of degree at most two. Set $d=b=A=2$, $P=22$, $D=24$, $k=65$. Then $1+k/3-D=-4/3<-1$. With one fewer pair the exponent is $-1$, which misses the strict margin for this estimate.

**Finite agreement.** Only the term $-(\lambda e)^2$ changes. Hence embedded reductions agree modulo $L$ and (6) applies everywhere. If a positive point has height at most $R$ and $e>0$, then
$h-1-e(m-M)\ge M-R>R$. Even discarding all other negative terms gives $w\le1-(M-R)^2+R(R-1)<1$, impossible. At $e=0$ the graphs coincide.

**Exact count at $t=1$.** Both tags are bits, mutually exclusive. Each supplementary pair contributes $m$ choices. The other choices are as follows.

| $(e,r)$ | Conditions | Count before supplementary pairs |
|---|---|---:|
| $(0,0)$ | All four pairs free, $h=n_j=1$ and the remaining entries forced | $m^4$ |
| $(0,1)$ | Reserve with $a_1=2$, $a_2=a_3=a_4=1$, $h=n_j=1$ | $[m\ge2]$ |
| $(1,0)$ | Only if $\lambda=0$ and $m\ge M$, with $h=m-M+1$, $a_2=a_3=a_4=1$, $n_j^4\le m$ | $[\lambda=0][m\ge M]\,m\lfloor m^{1/4}\rfloor^3$ |

The indicator $[i=1]$ is a fixed coefficient. In the reserve row the forced $a_1=2$ excludes $m=1$, when the tag would exceed the height. Each triple has uniquely determined $z_j=n_j^2$ and $v_j=m+1-n_j^4$. Thus every valid coordinate is at most $m$ and the height is exactly $m$.

The exact extra coefficient for $\lambda=0$ is $c_m=[m\ge M]\lfloor m^{1/4}\rfloor^3/m$. It has an exact signed lattice sum with denominator $m^2$ by counting $1\le i\le m$ and three positive integers $n_j$ satisfying $n_j^4\le m$ when $m\ge M$. This is a bounded semialgebraic summand with zero error, hence meets accuracy $A=2$. The coefficient for $\lambda=L$ is zero.

**Pole computation.** The normalized difference of the $t=1$ counts is
$$
[m\ge M]\frac{\lfloor m^{1/4}\rfloor^3}{m}
=[m\ge M]\big(m^{-1/4}+O(m^{-1/2})\big),
$$
since $0\le u^3-\lfloor u\rfloor^3\le3u^2$ for $u\ge1$. The $t\ge2$ tails are holomorphic for $\Re s>-4/3$ by the dyadic proof. Consequently on $\Re s>1/2$,
$$
Z_L(D+s)=\zeta(s-2)+\sum_{m\ge2}m^{-2-s}+E_L(s),\qquad
Z_0(D+s)-Z_L(D+s)=\zeta(s+1/4)+E_*(s),
$$
where $E_L,E_*$ are holomorphic there. Removing the first $M-1$ terms adds an entire function.

For completeness, the required continuation of $\zeta(z)$ follows by summing the integrals of $x^{-z}$ over $[m,m+1]$ and subtracting their Taylor polynomials. More explicitly for $J=1,2,3$ one has initially on $\Re z>1$
$$
\frac1{z-1}=\sum_{\ell=0}^{J-1}\frac{\binom{-z}{\ell}}{\ell+1}\zeta(z+\ell)+R_J(z).
$$
The remainders are holomorphic for $\Re z>1-J$ by the uniform bound $O_K(m^{-\Re z-J})$ on compact sets from differentiating $x^{-z}$. Solve successively for the $\ell=0$ term. The possible shifted poles at $z=1-\ell$ for $\ell>0$ cancel against the binomial coefficient. Thus only $z=1$ remains, with residue one, through $\Re z>-2$. This proves the pole claim without any hypothesis about automorphic functions.

**What is tested.** The verifier takes $R=8$, the nine specified primes and $M=17$. It checks the prefix inequality even after discarding the other squares, and enumerates the independent tag, pair and triple counts in factored form through $m=82$. The difference starts on the tagged stratum at $m=17$ with normalized value $8/17$. Independently it enumerates **all** positive points of the small graph $w=1-(m^2-a)^2+(t-1)(t-m^3)$ through height $16$ and differences the cumulative counts. For $a=1$ there are five points and the truncated sum at exponent three is $227/200$. This last graph is a small specialization without the padding estimates.

**NO_FORCED_LINK.** Even a pole on the first listed real line can arise for a reason unrelated to cuspidal zeros. In the manuscript rule an ordinate at zero on that line would have even order by doubling. The example's simple pole cannot satisfy that rule. The specially compiled graph is a strict extra hypothesis. The obstruction covers arbitrarily long finite observations and all unmarked finite-field counts. It makes no assertion that a fully specified polynomial or the entire infinite height sequence lacks information.

## 4 · A common finite operator construction and its limits

### 4.1 Stage A -> B

Start with finite-dimensional spaces, their actual linear maps, and, when given, integral lattices, a form or a marked vector. Tensor contraction, composition, image, exterior powers and trace are intrinsic. An ordered lattice basis is needed only for computations. The input that makes each question well-defined is different.

| Source | Stage A | Stage B | Extra data needed for the interpretation |
|---|---|---|---|
| I | A cut $U^*\to W$, or a family of slices with shared intermediate object | Image dimension, nonvanishing of exterior powers, local image lengths | Choice of cut, integral models and norms for heights, admissible price and arithmetic for a categorical conclusion |
| XVIII | A positive form, a skew endomorphism and a mark $x$ | Orthogonal projections and $\operatorname{tr}(P_j(x\otimes x^\flat))$ | $x^\flat(y)=S(y,x)$ for real $x$, calibration and an isometric comparison for arithmetic heights |
| XX | A finite Frobenius set, or a finite list of rows and weights | Permutation traces and cycle counts, or coordinate multiplication on row functions | Positive integral embedding for heights, uniform automorphic and analytic inputs for the stated divisor |

**Finite theorem linking the operations.** Let $L$ be a free integral lattice of finite rank, $A$ an endomorphism, $v\in L$, and
$$
K_d:\mathbb Z[X]_{<d}\longrightarrow L,\qquad f\longmapsto f(A)v.
$$
After base change to a field the least dimension of an intermediate vector space in a factorization of $K_d$ equals the largest $j$ for which $\bigwedge^jK_d\ne0$. This follows by reducing to a padded identity. At positive rational rank $r$, the $r$-minors generate the ideal $(\Delta)$, invariant under unimodular basis changes by multilinearity. Reduction loses rank precisely at primes dividing $\Delta$. For positive depth $n$ the local loss in the saturated image is $\sum_i\min(n,e_{pi})$, since a pivot $p^{e_{pi}}$ misses exactly that many digits modulo $p^n$. Its increase from depth $n-1$ to $n$ is $\#\{i:e_{pi}\ge n\}$. Subtracting this increase from $r$ gives the exact approximation rank for **absolute** congruence modulo $p^n$ on the given lattice. For relative precision as in Section 1.3 first subtract the valuation of the entry gcd from each exponent. At $p=2$ the scalar matrix $[2]$ needs rank zero for one absolute digit and rank one for one relative digit. Both path matrices below are primitive.

For a positive form and self-adjoint $A$ the Gram matrix of $K_d$ has entries
$$
G_{ij}=S(A^iv,A^jv)=S(v,A^{i+j}v)
=\operatorname{tr}(A^{i+j}(v\otimes v^\flat)),\qquad 0\le i,j<d.
$$
It has the same rank over the reals by positivity. The trace formula is the diagonal sum for a rank-one map. With $A=-D^2$ these are (5). For a permutation $F$, the trace of $F^j$ sums the marked traces over the orthonormal point basis. Its Gram kernel uses $F^{j-i}$ because $F^*=F^{-1}$. Replacing that difference by a sum requires a different adjoint hypothesis. No metric is needed for the trace itself.

**Shared calculation.** In path edge coordinates clear denominators by $v=6Ux=(6,3,2)^t$ and set $A=-J_a^2$. For $K_2=[v,Av]$ the two cases have rank two and gcd of maximal minors six. The Gram determinants are respectively $468$ and $360$, directly the sums of squares of their minors. Both cut ranks drop to one at $2,3$ and both truncated losses there are one at every positive depth. Yet their marked energies differ. At $13$ in the first case and $5$ in the second the Gram matrix loses rank while $K_2$ has full rank. A positive real Gram argument cannot be transported to arbitrary residue fields. In the four-cycle fiber over $3$, the orbit of a single root is a permutation basis, $K_4$ is unimodular and the traces are $0,0,0,4$ periodically. Even an identity matrix of size two has trace zero in characteristic two, so reduced trace need not recover dimension.

### 4.2 Local repository cross-check

The comparison is static at the indicated checkouts. Only the following concrete definitions and identities are used.

| Checkout and path | Actual operation | Extent of agreement |
|---|---|---|
| `Foundation-0/definition` at `214f420999fe87985c0e99fe037db1b4dcd6a8b6`, `lean/Definition/PlaceLattices.lean:24-42,299-309,579-586` | The generic rank module is distinct from the place module. `truncatedIndex` subtracts the value of the mapped lattice plus the depth ball from that of the image lattice. Multiplication by two loses one digit at depth one. | For a saturated lattice target this is exactly the local length in Section 4.1. The general module axioms do not assert the choice of our $K_d$. |
| Same checkout, `lean/Definition/AdelicSlope.lean:87-98,132-140` | A positive weight and a local-to-global index hypothesis enter the height inequality. The total index is a finite weighted sum. | A concrete comparison for the logic of a height budget. The weights in that file are rational. The logarithms and the exponential-saving region in (3) require their own argument. |
| `Foundation-0/math0` at `bb2f250e2ebd0c4d0298f21e966a91a6d15c0ad6`, `certs/graph-theory/spectral-flow/spectral_flow/hodge.py:197-225` | The code checks projector symmetry, idempotence, trace, orthogonality, images and resolution of identity with denominators cleared. | This matches the algebra in (5) after passage to the energy metric. The checked Hodge subspaces do not define a canonical $D$ on our path. |
| Same checkout, `certs/algebra/finite-fields-berlekamp-frobenius/verify_factors.py:82-97,113-131` | Frobenius on a polynomial quotient, a fixed-space check and gcd splitting of fibers. | Arithmetic in a polynomial quotient also computes our root counts. A fixed-algebra dimension counts orbits in the reduced case. A permutation trace counts fixed points. A four-cycle gives one versus zero. |

The index labels for shtukas, motives and spectral zeta functions are suggestions for comparison. They supply no maps in this proof. **NO_FORCED_LINK** between complexity, the scale of a height and a complete cuspidal divisor. In particular the common construction permits arbitrary marks and lattices, and the graph example varies a positive height filtration while holding every abstract finite-field count fixed.

## 5 · Reproduction and scope of the checks

Run `python3 -B verify_curve389_frontier_theorems.py` with Python 3.10 or newer. The self-contained verifier uses integer and rational arithmetic. The cubic extension is represented by rational matrices. No complex floating-point or numerical logarithm is used. The modular prime lists are explicit. Checks raise on a false predicate even under optimization. A matched null requires a predicted failure of a stronger statement, with a positive control or a directly evaluated opposite value.

The code exhausts the two-component factor pairs for the dyadic shortness test at depths two through four. The other exhaustive grids are all $2\times2$ matrices for the small shared-map and coefficient tests over $\mathbb F_2,\mathbb F_3$, all such residues modulo $4,9$ for one-column factorization, and all parameter pairs for the nine marked-fiber runs. The rational grid and larger examples are witnesses. Enumeration over a small grid never stands in for a universal proof. The code prints raw moments, exact truncated sums and per-section counts. The proof of the delayed pole uses a convergent remainder estimate, beyond the finite sample. The quoted source and repository references are provenance and are not runtime dependencies.

