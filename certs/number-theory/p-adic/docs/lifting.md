# Lifting and reconstruction

## Newton traces

Tag `[30,p,f,d,[[k,x],…]]` stores the coefficients of an integer polynomial
in ascending degree, followed by the derivative valuation and the trace.
Each residue satisfies

$$
0\le x<p^k,\qquad v_p(f'(x))=d<k,\qquad f(x)\equiv0\pmod{p^{k+d}}.
$$

These imply the strict [Hensel hypothesis](https://kconrad.math.uconn.edu/blurbs/gradnumthy/hensel.pdf).
A transition adds $p^k t$ to $x$. Python solves

$$
t\equiv-\frac{f(x)}{p^{k+d}}\left(\frac{f'(x)}{p^d}\right)^{-1}
\pmod{p^{k-d}}.
$$

C checks compatibility and the linearised equation modulo $p^{2k}$.
Terms of Taylor order at least two vanish at that modulus. The derivative
keeps valuation $d$ since the change is divisible by $p^k$. Hence the new
precision is $2k-d$, doubling the excess $k-d$. For a simple root, $d=0$.
A finite trace records lower bounds on precision. The same argument gives
the continuing lift by induction.

Tag `[31,p,f,seed,e,d,h]` checks exact residual and derivative valuations
$e,d$, the inequality $e\le2d$, and absence of any root modulo $p^h$ by
exhaustion ($p^h\le4096$). The polynomial is monic, so a root of negative
valuation is impossible by dominance of the leading term. The failed
Hensel hypothesis alone would be inconclusive.

For odd units, being a square in $\mathbb Z_2$ is equivalent to being
$1\bmod 8$. Every odd square has that residue, and a radicand with that
residue admits a lift from 1. For $x^2-17$, the seed 3 gives $e=3,d=1$.
Radicands 3 and 5 at seed 1 give $e=1,2$ respectively and fail modulo 4
and 8. For $x^2-7$ at 7 the seed 7 gives $e=1<2d=2$. Equality occurs
for $x^2-18$ at 3 with seed 3, which fails modulo 27.

## Teichmüller representatives

Tag `[32,p,k,[w(1),…,w(p-1)]]` covers the entire unit group modulo $p$,
with $p\le257$. The generator computes $a^{p^{k-1}}\bmod p^k$.
Both verifiers check the residue, the $(p-1)$st power and multiplicativity
for every pair of units. The power equation has unit derivative at each
nonzero residue, giving uniqueness. The zero representative is omitted.

Shared records require $p^k<2^{62}$, including the residual modulus
$p^{k+d}$ for Newton traces. For larger Python precisions, use
`lifting.verify_unbounded(r)` on trusted-size records from `hensel`,
`teichmuller` or `dixon`. The polynomial degree cap of 64 and matrix
dimension cap of 16 still apply.

## Linear systems

Tag `[50,p,A,b,R,digits,u,v]` certifies $Ax=b$. Python recomputes the
modular inverse $R$ by elimination. Beginning with $r_0=b$, it checks
[Dixon lifting](https://desteffy.github.io/papers/OSLifting.pdf) by

$$
d_j=Rr_j\bmod p,\qquad r_{j+1}=(r_j-Ad_j)/p.
$$

C checks $AR=I\bmod p$ and tests $Ax_j=b\bmod p^j$ at each prefix
$x_j=\sum_{i<j}d_i p^i$. This determines every digit because $A$ is
invertible modulo $p$ and therefore modulo $p^j$.

For $M=p^k$ both require $v>0$, $p\nmid v$, primitive $(u,v)$ and
$2\max(v,\lVert u\rVert_\infty)^2<M$. Python reconstructs via the
extended Euclidean algorithm. C checks $v x_k\equiv u\pmod M$ directly.
Two fractions within this bound have cross-difference of magnitude less
than $M$, so congruence forces equality. Both check the exact integer
residual $Au-vb=0$.

## Conditioning experiment

Tag `[51,p,A,b,R,digits,u,v,s,B]` adds a scaled Hilbert matrix
$A_{ij}=s/(i+j-1)$ with indices starting at 1 and a coordinate vector
$b$. The generator uses $s=\mathrm{lcm}(1,\ldots,2n-1)$ and the
[integer inverse formula](https://nhigham.com/2020/06/30/what-is-the-hilbert-matrix/).
The verifiers check $AB=sI$ and

$$
p^{k-1}\le\kappa_\infty(A)
=\lVert A\rVert_\infty\lVert B\rVert_\infty/s <p^k.
$$

For $n=13$, $s=26771144400$, $b=e_{13}$ and
$\kappa_\infty=3973227027104126782/3$. Nine digits at 107 give
$v=396$ and $\lVert u\rVert_\infty=64664600$. All input entries are
exactly representable in binary64. The isolated, non-verifying
`python3 -I -B scripts/binary64.py` uses elimination with partial pivoting.
It measures the relative infinity norm of the forward error against $u/v$
and gives about 29% for this system on the test machine.

In general the digit count depends on solution height. For this family
$O(\log\kappa_\infty)$ digits suffice for any admissible prime. Indeed
$B_{nn}=(2n-1)\binom{2n-2}{n-1}^2\ge4^{n-1}$ and
$\kappa_\infty\ge\lVert B\rVert_\infty$. Also
$L(m)=\mathrm{lcm}(1,\ldots,m)\le8^m$ by induction, since $L(m)$ divides
$L(\lceil m/2\rceil)\binom{m}{\lfloor m/2\rfloor}$ by counting prime
powers. Thus both $s$ and the entries of $Bb$ grow at most polynomially
in $\kappa_\infty$. Applying the reconstruction bound to $Bb/s$ gives
the claim.
