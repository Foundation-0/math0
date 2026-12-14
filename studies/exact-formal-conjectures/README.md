# Exact defects for Dittert, Conway’s 99-graph and complementary sequences

For a $3\times3$ uniform matrix, add $2^{-30}$ to the diagonal of the leading $2\times2$ square and subtract it from the other two entries. The exact loss in Dittert’s functional is $2^{-59}/3$. Summing the permanent in lexicographic order in binary64 gives a **gain** of $2^{-52}$. At orders four and five the same calculation gives a tie.

In the [Dittert certificate](dittert.json) the loss disappears during arithmetic. A [rational quotient](conway.json) rounds entry by entry to one with an admissible spectrum. A [binary pair](golay.json) has exactly flat power at every frequency of the unpadded transform, yet its aperiodic sidelobe energy is eight.

## Reproduce

Run from this directory on Linux or macOS with Python 3.10 or later, a C11 compiler supporting `__int128` and both sanitisers, and Lean 4.36.0 with `leanchecker`.

```sh
python3 -I -B verify.py
```

The script compiles in a temporary directory. It runs the generators and independent readers with `-I -B`, `-I -O -B` and `-I -B -W error`, then rejects a changed curvature block, a changed spectral residual and a Boolean replaced by an integer. The C builds use `-Wall -Wextra -Werror -std=c11` with `-O3` and with `-O1 -g -fsanitize=address,undefined -fno-omit-frame-pointer`.

Both binaries emit the concatenation of `dittert.json`, `conway.json` and `golay.json`, including final newlines. Its SHA-256 is `2c103a5152e35f3e71eb9e5a00ab6237074ea523b6fba32eabca586e03c60b1e`. Rational fields are reduced numerator and denominator pairs. Only the Python diagnostics use floating point. C simulates the Dittert rounding with integers and checks the exact conditions behind the other pass flags.

## Dittert’s functional

Write $U=J_n/n$, $m=n-1$, $k=n-2$ and $f=k!$. On nonnegative matrices of total mass $n$, the defect is

$$
F(A)=2-n!/n^n-\prod_i r_i-\prod_j c_j+\operatorname{per}(A),
$$

where $r_i,c_j$ are the row and column sums. For the face $A_{00}=0$, take $B$ with that corner zero, the rest of its first row and column $1/m$, and the remaining square $k/m^2$. Both centres are doubly stochastic. The boxes allow the individual row and column sums to change.

| Order | Radius $r$ | Contraction at $U$ | Contraction at $B$ | Sharp face gap $F(B)$ | Quadratic coefficient at $U$ | At $B$ |
|---|---|---|---|---|---|---|
| 3 | $2^{-14}$ | 15/64 | 15/32 | 1/36 | 2/3 | 0 |
| 4 | $2^{-16}$ | 477/1024 | 477/1024 | 13/2592 | 1/4 | 2/9 |
| 5 | $2^{-18}$ | 34875/65536 | 34875/65536 | 1473/1280000 | 12/125 | 3/32 |

At $U$ take every $U+X$ with $\sum X_{ij}=0$ and $\max |X_{ij}|\le r$. At $B$ impose $X_{00}=0$ as well. In order three on the face, replace $X$ by $tD+Y$ with $|t|\le r$, $Y$ in the same box and $\langle D,Y\rangle=0$. Here $D$ is the checkerboard $\left(\begin{smallmatrix}1&-1\\-1&1\end{smallmatrix}\right)$ supported on the first two rows and columns of the lower square. At $U$ use the leading square instead.

For either centre $P$, the identity $F(P+tD)=F(P)+ct^2$ holds throughout the feasible line. Row and column sums stay fixed. The two varying rows give a polynomial of degree at most two. Symmetry kills the linear term and $c$ is twice the complementary permanent. At $t=2^{-30}$ the binary64 differences on the face are all zero. Only the order-three tie is exact. Counting the matches of the first row and column gives $\operatorname{per}(B)=f(k/m^2)^k$. On the order-three ridge even the free cofactors remain equal as $t$ changes.

### Why the closed boxes work

The projected gradient vanishes at each centre because the permanent cofactors agree on the free entries. Let $H$ be the defect Hessian restricted to the total-zero space, also fixing the corner on the face and removing the ridge direction in order three. With $s=n$ at $U$ or $m^2$ at $B$, put $d=s^k$. [The generator](dittert.py) forms the integer matrix $d(32H-I)$ by congruence in the following basis.

* A contrast $h_i$ has $i$ ones followed by $-i$ and zeros. At $U$ take all tensor products of contrasts and the all-ones vector except the constant product.
* At $B$ extend the contrasts of length $m$ by a leading zero. Write $e=e_0$, $o=\mathbf 1-e$, $v=me-o$. Take $(v\otimes o,o\otimes v)$, then $(e\otimes h_i,o\otimes h_i)$ and their transposes, then all $h_i\otimes h_j$. Omit the flat product in order three.

For the line products the centre Hessian contributes $[i=p]+[j=q]$ at cells $(i,j),(p,q)$ after dropping a constant matrix on the total-zero space. The permanent contributes the complementary permanent when both indices differ, zero otherwise. The JSON stores singleton blocks and upper triangles $[a,b,c]$ of symmetric two-dimensional blocks. Bareiss elimination verifies that every leading minor is positive, giving Sylvester’s criterion. [The independent reader](replay_dittert.py) uses Ryser’s formula and polarises exact five-point second differences. It checks the Gram rank, vanishing cross terms, stationarity and the omitted null mode.

Thus $H_0>I/32$ on the indicated space at the centre. Let $\delta=r$, doubled on the order-three face. Products of $k$ factors change by at most $k$ times the largest change times the largest factor to power $k-1$. Line sums change by at most $n\delta$ and stay below $9/8$. Entries stay below $5/8$. Summing across an ambient Hessian row bounds the spectral norm of its symmetric error by

$$
E=k\delta\left[2n^2m(9/8)^{k-1}+m^2 f(5/8)^{k-1}\right].
$$

Orthogonal restriction preserves this bound. For the projected gradient the Krawczyk enclosure uses the fixed inverse $H_0^{-1}$ and the interval bound on $H-H_0$. The corresponding fixed-point map has derivative $I-H_0^{-1}H$. Its induced maximum norm is at most $32nE$, since $\lVert X\rVert_F\le n\max|X_{ij}|$. The table gives these bounds, all below one. On the ridge hold $t$ fixed and centre the map at $B+tD$, using the same preconditioner at $B$. The map fixes the centre and contracts the closed box into itself.

Integrating the Hessian along a segment gives a defect increase of at least $(1/32-E)\lVert X\rVert_F^2/2$, with $Y$ in place of $X$ on the ridge. This proves strict loss away from $U$, and the sharp face minimum with equality only at $B$ or on the specified ridge. From any point of a face box one can also move mass $u\in[0,r]$ from cell $(1,1)$ to $(0,0)$. The same entry and line caps still hold. Each partial derivative is bounded in magnitude by $M=2(9/8)^m+m!(5/8)^m$, so `inward_floor` is the positive lower bound $F(B)-2rM$.

[Knopp and Sinkhorn](https://doi.org/10.1080/03081088208817459) treated the doubly stochastic boundary minimum. See [the problem statement and special cases](https://arxiv.org/abs/2312.00464) and [Dai et al.’s preprint claiming a general proof](https://arxiv.org/abs/2610.10545). The calculations here are local and independent of that claim.

## Conway’s 99-graph

A graph with parameters $(99,14,1,2)$ would satisfy $A^2+A=12I+2J$. On the orthogonal complement of the constants the roots are 3 and $-4$. Trace and dimension give the spectrum $14^1,3^{54},(-4)^{44}$. Each neighbourhood is seven disjoint edges, giving $99\cdot7/3=231$ triangles. The three rows of `krein49` are $49q_{ij}^\ell$ for $(i,j)=(3,3),(3,-4),(-4,-4)$ in the displayed spectral order. The normalisation is $99(E_i\circ E_j)=\sum_\ell q_{ij}^\ell E_\ell$. All entries pass nonnegativity.

For cell sizes $s$, an equitable quotient obeys $Q^2+Q=12I+2\mathbf1s^\top$. We enforce row sums, balance $s_iQ_{ij}=s_jQ_{ji}$, capacity and internal degree parity.

* Among two cells of sizes $a,99-a$, $1\le a\le49$, 19 positive cross-degree pairs satisfy these preliminary constraints. Eight survive the walk equation. Each record gives $[a,Q_{12},Q_{21}]$. A zero cross-degree is impossible because every non-edge has common neighbours.
* For three cells of size 33, 260 of the $15^3$ off-diagonal triples pass the preliminary constraints. Only $(6,6,6)$ survives. This gives $Q=6J-4I$. Switching the first cell preserves the Seidel spectrum by diagonal sign conjugation but changes degrees to $56,35,35$. Any nontrivial cut preserving degree 14 would require both sides to have even size.

Set $v=(1,-1,0)^\top$ and $W=Q-2^{-54}vv^\top$. This is a rational relaxation. Binary64 stores exactly $Q$ and the spectral error on the rounded input is zero. The true restricted root $\lambda=-4-2^{-53}$ violates interlacing and makes characteristic-polynomial divisibility impossible. In `dyadic` the exponent, rounding flag and nonintegrality flag precede $2^{106}(\lambda-3)(\lambda+4)=63050394783186945$. For the proposed compressed projectors $R=(W+4I-6J)/7$ and $S=I-J/3-R$, the sum of all entries of $R\circ S$ is $\operatorname{tr}(RS)=-(\lambda-3)(\lambda+4)/49<0$. This also contradicts Schur positivity.

See [Brouwer and Haemers](https://aeb.win.tue.nl/2WF02/spectra.pdf) for equitable partitions and Krein parameters, and [Cesarz and Woldar](https://doi.org/10.5802/alco.418) for orbit restrictions. A surviving quotient gives no graph construction or global existence verdict.

## Golay and Butson–Hadamard tests

For polynomials $A,B$ with $L$ coefficients in $\{1,-1\}$, complementarity requires $A(x)A(x^{-1})+B(x)B(x^{-1})=2L$. At one this rules out $6,14,22,24,28,30$ by two squares. **Length 18 passes** with $0^2+6^2=36$. For each listed length, including 18, take the recorded prime $p\mid L$. Over $\mathbb F_p$ let $r$ be the lesser order of vanishing of $A,B$ at one. Multiply by $x^{L-1}$ and set $x=1+t$. The coefficient of $t^{2r}$ on the left is $(-1)^r(a_r^2+b_r^2)$, for the two coefficients at order $r$. At least one is nonzero. The residue tables for $3,7,11$ exclude cancellation, while the right side vanishes. This is the [Eliahou–Kervaire–Saffari restriction](https://doi.org/10.1016/0097-3165%2890%2990046-Y). [Schmidt’s survey](https://arxiv.org/abs/1602.03722) gives the wider length problem.

The length-eight pair has summed aperiodic lags $(0,0,2,0,-2,0,0)$. Wrapping cancels the two defects. An eight-point FFT therefore sees power 16 to within $10^{-12}$ at every bin. [The discrete reader](replay_discrete.py) evaluates all eight powers in $\mathbb Z[X]/(X^4+1)$. This is sampling aliasing even in exact arithmetic.

For $q=2^{56}$ let $\zeta$ be a primitive $q$-th root. Take rows $(1,1)$ and $(1,\zeta^{q/2+1})$. The phase fraction rounds to $1/2$ and the Gram residual passes a $2^{-50}$ threshold. Even the true chord is shorter than that tolerance. Reducing modulo $\Phi_q=X^{q/2}+1$ gives $1-X$ with field norm $\Phi_q(1)=2$. The candidate fails orthogonality. Separately, a $BH(15,3)$ determinant would have Eisenstein norm $15^{15}$. Since $x^2-xy+y^2$ vanishes modulo five only when both coordinates vanish, its nonzero values have even valuation at five. This recovers [de Launey’s exclusion](https://doi.org/10.1016/0378-3758%2884%2990062-4). Neither test decides general Butson orders or binary Golay lengths.

## Proof and timing scope

The three Lean files use only `Init` submodules. The audit counts 22 theorems including two private helpers, each with `[]`, and runs `leanchecker --fresh` separately per module under a 250 MiB RSS limit. Lean checks the reduced minors, rational margins and ridge identities, the two quotient restrictions, the switching parity and dyadic obstruction, the finite residue and lag tests, and the Eisenstein descent. The continuous estimates and the reductions from graphs, sequences and matrices to these arithmetic conditions are justified above in prose.

`verify.py` compares 3,375 sample triples against an independent five-row permutation sum, the unique three-cell survivor and direct sign products. It times 6,912,000 checks per kernel, including process launch, and compares the optimised and sanitised totals modulo $2^{64}$. One check means one of the following.

* Evaluate the exact order-five defect for a centred $3\times3$ perturbation $X/2^{30}$. The four free integers lie in $[-1024,1023]$. Expanding by the number of perturbed rows gives $125\cdot2^{90}F=3\cdot2^{30}\lVert X\rVert_F^2+10\operatorname{per}(X)$.
* Test one equal three-cell degree triple, cycling through the full range 2,048 times.
* Sum all 17 squared sidelobes of one length-18 pair.

The rate is printed separately for each kernel against a reference of five million checks per second. It is informational only and never fails the run. It excludes certificate generation and kernel replay.

**N0** covers the established inequalities and exclusions cited above. The explicit local boxes, finite quotient counts and reproducible diagnostic failures are also labelled **N0**: no prior-art record is kept for them, so no **N1** claim is made. There is no **N2** priority claim.
