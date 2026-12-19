# Primitive sums and corrupted polynomial probes

From this directory, with the two C executables in `ENGINE_BIN`, run

```sh
"$ENGINE_BIN/abc_scan" 20000
python3 -I -B explicit.py 20000 --eps 1/2
python3 -I -B test.py
```

## Effective bound and finite sweep

[OpenAI, *The abc conjecture*, December 11 edition](https://github.com/openai/math/blob/main/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L124-L137)
defines $\operatorname{tow}_0(t)=t$ and $\operatorname{tow}_{j+1}(t)=2^{\operatorname{tow}_j(t)}$.
The statement reads

```tex
\begin{mainthm}[Effective $abc$]\label{thm:abc}
Let $\eps>0$ be real and put $N=1+\lceil 1/\eps\rceil$.
For all coprime positive integers $a,b,c$ with $a+b=c$,
\begin{equation}\label{eq:explicit}
 c\le\max\big\{\tow_6(10^{15}N),\,\rad(abc)^{1+\eps}\big\}.
\end{equation}
In particular $c\le K_\eps\rad(abc)^{1+\eps}$ with
$K_\eps=\tow_6(10^{15}N)$. For rational $\eps>0$ the least
possible $K_\eps$ is computable.
\end{mainthm}
```

The three-term statement has no four-term exception clause. For rational
$\epsilon=u/v$, the paper's “The least multiplier” paragraph uses the cutoff

```tex
\[
 B_\eps=\max\left\{
   \tow_6\big(10^{15}(1+\lceil 2/\eps\rceil)\big),\,
   2^{\lceil 2+\eps\rceil}\right\}.
\]
```

We leave towers symbolic. `abc_scan` sweeps $1\le a\le b$, $a+b=c$ up to
the inclusive limit (2 through 1,000,000). A radical sieve supplies the distinct
primes of each $c$. Marking their multiples excludes the non-coprime $a$.
For surviving pairs, the integer $R=\operatorname{rad}(a)\operatorname{rad}(b)\operatorname{rad}(c)$
fits in 64 bits. Only hits with $R<c$ need logarithms. Output starts with
`scan limit primitive_count hit_count CPU_seconds triples_per_second`, followed
by up to five `top a b c R quality` lines ranked in binary64. `--hits` prepends
every hit. Time includes sieving and the optional hit output.

For the finite maximum, `explicit.py` compares $c^v/R^{u+v}$ exactly on those
hits and $(1,1,2)$. Every non-hit has multiplier at most $c^{-\epsilon}\le 2^{-\epsilon}$.
A local optimized run through 20,000 took 0.084535 CPU seconds for 60,795,198
primitive sums (719,171,917/s), including 204 hits. The top quality was
1.5678872644 at $(1,4374,4375)$. With $\epsilon=1/2$, the largest **squared**
multiplier in this sweep was $3125/1512$. This is a lower bound on the
global squared optimum.

The script separately factors [Nitaj's Table I, rows 1, 2, 4 and 9](https://nitaj.users.lmno.cnrs.fr/abc.html),
including the examples of Reyssat, de Weger, Browkin and Brzezinski, and Nitaj.
For Reyssat's $(2,6436341,6436343)$, $R=15042$ and $q=1.6299116841$.
At the same increment, $K=\operatorname{tow}_6(3\cdot 10^{15})$. The explicit
threshold exceeds this $c$ by a factor $K/6436343$. The exact squared ratio
of the published multiplier to the one required by this triple is
$K^2\cdot279726264/3404825447$. Even the quality ceiling divided by observed
quality is $\operatorname{tow}_5(3\cdot10^{15})/\log_2(6436343)$.

## Dual packets

[Section `sec:decoder`](https://github.com/openai/math/blob/main/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L2455-L2603)
uses the following tests, robust decoding identities (`decoder:robust`) and pairing.

```tex
\[
 \pi:V\longrightarrow\F_p^b,\qquad
 \pi(v)=(\langle v,M\rangle)_{M\ \text{of small weight}\ \le aqP}.
\]
\begin{align*}
 \mathcal D_m(v\otimes(S_{i,1}-S_{i,\ell})x)&=0
   &&(v\in\mathcal G_{i,m},\ \text{all }i,\ell),\\
 \mathcal D_m(v\otimes S_{i_*,1}x)&=\pi^{\otimes n}(v)\otimes x
   &&(v\in\mathcal G_{i_*,m}).
\end{align*}
\[
 \bigl(\mathcal D_m(v\otimes u)\bigr)_M
       =\langle v,MF'\rangle u,\qquad u\in\F_p^r .
\]
```

The hypothesis on $v$ permits arbitrary factors at up to $\beta n$ positions,
with the other factors in the prescribed jet packets. At the target, the output
**retains** the arbitrary factors' projected coordinates. A perturbation in
$\ker\pi$ vanishes. A change in those coordinates can change the output.

`jets.section` and `jets.dual_decode` implement a small rational model of this
pairing. Each functional on polynomials through degree four is stored as five
moments. Its projection takes the first two. At centre $g$, lift $(a,b)$ by
$a\,\mathrm{ev}_g+(b-ga)\,\partial_g$. For three masked coordinates set
$h_j=1-3(T_j-m_j)^2+2(T_j-m_j)^3$ and
$F'=h_1h_2+h_1h_3+h_2h_3-2h_1h_2h_3$.
The flat values of $h_j$ at $m_j,m_j+1$ are 1 and 0. The eight squarefree
tests recover the projected tensor at the first label and give zero at the
second, even with one arbitrary factor. The test covers 120 basis products.
This model uses a scalar selector in place of the full Witt-vector and
matrix construction.

## Bivariate multiplicity probing

For actual correction of unknown packet errors, the separate experiment
uses the line restrictions of [Kopparty, Saraf and Yekhanin](https://sites.math.rutgers.edu/~ss1984/highratelocal.pdf).
Here the five directions and seven nodes are fixed over the rationals.
`jets.encode` takes coefficients keyed by $(i,j)$ of total degree at most
four. At $(t,mt)$ the packet $(f,f_x,f_y)$ supplies the value and derivative
$f_x+m f_y$ along the line. The coefficient of $t^d$ on a decoded line is
a polynomial of degree at most $d$ in $m$. Interpolating it recovers the
coefficients of every monomial of total degree $d$.

`jets.decode` solves the confluent Welch–Berlekamp system over fractions,
divides by the error locator and checks the packet disagreement count.
`jets.decode_binary` uses the independent C11 Newton/Hermite subset search,
then interpolates in slope in binary64. The C program reads a slope followed
by seven triples at $t=-3,-2,-1,1,2,3,4$. It emits three rows of five
ascending coefficients or `reject`, for jets, Reed–Solomon and interpolation
on the first five values. The absolute binary64 tolerance is $10^{-8}$.

The sweep replaces all three entries at each indicated position. It tries
every subset of that size, using the same positions on all five lines.
Entries are recoveries of all 15 coefficients. Exact and binary64 counts agreed.

| Bad positions per line | Order-two jets | Reed–Solomon | Plain Lagrange |
|---:|---:|---:|---:|
| 0 | 1/1 | 1/1 | 1/1 |
| 1 | 7/7 | 7/7 | 2/7 |
| 2 | 21/21 | 0/21 | 1/21 |
| 3 | 0/35 | 0/35 | 0/35 |

The comparison holds point count fixed. Jets transmit three scalars per
point versus one for the other methods. The two-error radius applies per
line. Beyond the radius, a decoder can reject or return a different polynomial.
Maximum absolute coefficient error among successful binary64 runs was
$8.116\cdot10^{-13}$. With constant term $2^{60}+1$, exact recovery still
worked and binary64 lost the offset. For a probe with widely separated
scales, normalize before sampling or retain rational packets.
