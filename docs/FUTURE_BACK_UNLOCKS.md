# Future-back unlocks for big descents

The same Fibonacci defect which rules out real-rootedness leaves a positive leading coefficient in the ordinary log-concavity inequality. How much of the latter survives down to the constant term?

Labels: **proved** means an argument in this note, **finite** an exact computation backed by a script shipped here ([`future_back_unlocks_scan.py`](future_back_unlocks_scan.py) or [`future_back_unlocks_checks.py`](future_back_unlocks_checks.py), named at each use), **computed, not shipped** an exact computation reported without a script in this PR, **open** a strategy or question rather than a result.

## Cassini versus Pascal

[ERZ26, Conjecture 4.6] concerns every pattern set of size one or two. The closed form below counts one class: permutations avoiding 123 and 132, by their number of big descents (adjacent drops of at least two). The repository study [`erz26-big-descent-composition-bijection`](../studies/erz26-big-descent-composition-bijection/README.md) proves this closed form in Lean (`BinomialClosedForm`, with the summation index $m=k+1-j$). For that class, write $B_n(t)=\sum_k b_{n,k}t^k$ and take binomials outside their combinatorial support to be zero.

$$
b_{n,k} = \sum_j \binom{k+2-j}{j} \binom{n-k-2+j}{k},
\qquad \Delta_k(n)=b_{n,k}^2-b_{n,k-1}b_{n,k+1}.
$$

**Proved.** With $F_0=0$ and $F_1=F_2=1$, the first binomials sum to $F_{k+3}$, so for fixed $k$,

$$
b_{n,k} = \frac{F_{k+3}}{k!} n^k + O(n^{k-1}).
$$

Pascal contributes the ratio $(k+1)/k$ and Cassini gives $F_{k+3}^2 - F_{k+2} F_{k+4} = (-1)^k$. Consequently

$$
[n^{2k}] \Delta_k(n) = \frac{F_{k+3}^2 + (-1)^k k}{k! (k+1)!} > 0
\qquad(k\ge1),
$$

since $F_{k+3}\ge k+2$. This proves eventual positivity at each fixed index. Yet at $k=1$,

$$
\lim_{n\to\infty}\frac{b_{n,1}^2}{b_{n,0}b_{n,2}}=\frac{2\cdot3^2}{2\cdot5}=\frac95<2.
$$

**Proved.** Ultra-log-concavity (ULC) requires at least $2d/(d-1)$ for $d=\deg B_n=\lfloor2(n-1)/3\rfloor$. The degree follows from the closed form: a summand is nonzero only when $k\le n-2$ and $2k+2-n\le\lfloor(k+2)/2\rfloor$, which is equivalent to $k\le\lfloor2(n-1)/3\rfloor$, and the extreme $k$ has a nonzero term. The threshold follows directly. For $n\ge11$, $b_{n,0}=2$, $b_{n,1}=3n-7$ and $b_{n,1}^2-4b_{n,2}=121-(n-14)^2$. Thus the required nonnegative difference

$$
d[121-(n-14)^2]-(3n-7)^2
$$

is $-4,-22$ at $11,12$ respectively. From 13 onwards even $242(n-1)/3$ falls short of $(3n-7)^2$, with the gap increasing. Newton's inequalities therefore exclude real-rootedness for every $n\ge11$.

Run this test first on any family with positive leading weights $a_k/k!$ and growing row degree. If $a_k^2-a_{k-1}a_{k+1}=\pm c$, ordinary LC has leading numerator $a_k^2\pm kc$, whereas ULC divides out the factorial advantage asymptotically. A negative defect with $a_k^2>kc$ separates the two. Equality needs the next coefficient.

## Which positivity transfers?

* **Finite.** [`future_back_unlocks_scan.py`](future_back_unlocks_scan.py) scans every $r\times r$ minor of $(b_{n,k})$ with rows in $\{2,\dots,N_r\}$ and columns in $\{0,\dots,r\}$, for $r=2,3,4,5$ and $N_r=90,28,12,9$. It evaluates 25,434 minors (11,748 + 11,700 + 1,650 + 336) and finds none negative; the order-five count of 336 is the full count for rows 2 through 9 and columns 0 through 5.
* **Proved, with finite Sturm checks.** Each column is PF$_\infty$. Its generating function is $x^k\Phi_{k+2}(x)/(1-x)^{k+1}$ with $\Phi_m=\sum_j\binom{m-j}{j}x^{m-j}$. The recurrence $\Phi_m=x(\Phi_{m-1}+\Phi_{m-2})$ with initial terms $1,x$ gives nonzero roots $-4\cos^2(j\pi/(m+1))$ for $1\le j\le\lfloor m/2\rfloor$. Hence the column convolves shifts, positive two-term factors and geometric sequences. Exact Sturm counts in $(-4,0)$ agree for $m=2,\ldots,62$ (**finite**, check `sturm` in [`future_back_unlocks_checks.py`](future_back_unlocks_checks.py)).
* **Finite obstruction.** Array TP2 alone allows rows $(1,1,2),(2,3,7)$ with $9<14$ (check `tp2`). For $M_{r,c}=b_{\lceil3r/2\rceil+1,c}$ on indices $0\le r,c\le20$, let $M'_{r,c}=M_{r+1,c}$ (the same sequence of rows advanced by one index). Then $J=M^{-1}M'$ has 109 negative entries (check `shift`, in [`future_back_unlocks_checks.py`](future_back_unlocks_checks.py)). This rules out that production matrix.
* **Computed, not shipped.** Even for $b$, no fixed linear combination of the two adjacent row minors bracketing $n$ on columns $k-1,k$ fits $\Delta_k$ across the tested interior points ($6\le n\le29$, $2\le k\le7$). No script for this test is part of this PR.

## Put all three columns at the same origin

Let $P_r$ denote the polynomial extension of the sum for $n\ge r+2$. Set $s=k+3$, the earliest common validity shift, and $\nabla_+ f(n)=f(n+1)-f(n)$. Vandermonde gives

$$
A_{r,m}^{(s)}=\nabla_+^m P_r(s)=\sum_j\binom{r+2-j}{j}\binom{s-r-2+j}{r-m}.
$$

With zero padding, $(A_{k,m}^{(k+3)})^2\ge A_{k-1,m}^{(k+3)}A_{k+1,m}^{(k+3)}$ had zero failures for $2\le k\le30$, $0\le m\le k+1$ (**finite**, check `common` in [`future_back_unlocks_checks.py`](future_back_unlocks_checks.py)). Proving this pointwise inequality and controlling the mixed indices is **open strategy**. Squaring a sum introduces products the diagonal test never sees.

$$
\Delta_k(n)=\sum_{m=0}^{2k}c_{k,m}\binom{n-s}{m},\qquad
c_{k,m}=\sum_{i=0}^m(-1)^{m-i}\binom mi\Delta_k(s+i),\quad n\ge s.
$$

**Finite** (check `expansion` in [`future_back_unlocks_checks.py`](future_back_unlocks_checks.py)). All 60/60 expansions for $1\le k\le60$ have nonnegative integer coefficients at this minimal shift. Zeros occur, e.g. $c_{6,0}=0$. One certificate covers the entire tail. Direct checks for $2\le n\le k+2$ complete each column.

**Open strategy.** For a uniform proof, collect products of indices $a,b$ against $\binom ma\binom a{a+b-m}$, the number of pairs of subsets covering an $m$-set. This reproduces the differences through $k=20$ (**computed, not shipped**). A negative coefficient would refute this certificate strategy while leaving row LC open. **Open.** For a separate $p$-adic test, plot $(m,v_p(c_{k,m})-v_p(m!))$ for nonzero terms to track divisibility in the falling-factorial basis. Re-expand in powers before inferring root valuations from a Newton polygon.

## References

[ERZ26] Sergi Elizalde, Johnny Rivera Jr. and Yan Zhuang, *Counting Pattern-Avoiding Permutations by Big Descents*, Annals of Combinatorics 30 (2026), [doi:10.1007/s00026-026-00805-1](https://doi.org/10.1007/s00026-026-00805-1), [arXiv:2408.15111](https://arxiv.org/abs/2408.15111).
