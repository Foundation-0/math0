# Two-isogeny descent for six areas

Let $E_b$ be $y^2=x^3+bx$. For area $n$ use $b=-n^2$ and write
$E=E_b$, $E'=E_{-4b}$. The following orders are computed by exhausting
the two sets of squareclasses described below.

| $n$ | $\#(E(\mathbb Q)/\hat\phi E'(\mathbb Q))$ | $\#(E'(\mathbb Q)/\phi E(\mathbb Q))$ | $\dim\mathrm{Sel}_2(E)$ | Rank |
|---:|---:|---:|---:|---:|
| 1 | 2 | 2 | 2 | 0 |
| 2 | 4 | 1 | 2 | 0 |
| 3 | 4 | 1 | 2 | 0 |
| 5 | 4 | 2 | 3 | 1 |
| 6 | 8 | 1 | 3 | 1 |
| 7 | 4 | 2 | 3 | 1 |

## What each squareclass certifies

The isogeny $\phi:E\to E'$ with kernel $\{O,(0,0)\}$ sends an ordinary
point with $x\ne 0$ to $(x+b/x,y(1-b/x^2))$. The dual $\hat\phi$
uses the same formula on $E'$ followed by division of the coordinates
by $4$ and $8$. Their composite is doubling.

We use the classical isogeny Kummer map. On either curve with coefficient
$B\in\{-n^2,4n^2\}$ it sends $O$ to $1$, $(0,0)$ to $B$, and all other
points to $x$, modulo squares. Its kernel is the image of the isogeny
from the other curve. Over each completion, membership in its image is
equivalent to solubility of the covering

$$
W^2=dU^4+(B/d)V^4,\qquad (U,V)\ne (0,0).
$$

Here $d$ is a signed squarefree integer. For a prime $p\nmid B$,
a finite nonzero $v_p(x)$ forces $2v_p(y)$ to equal $v_p(x)$ or $3v_p(x)$.
Thus $d$ divides $B$, including at $2$ when $B$ is odd. For $B>0$
the real place excludes $d<0$.

Each remaining class gives one of two kinds of record.

* `quartic n B d point U V W` exhibits an integer solution. For $V\ne0$
  its image is $(dU^2/V^2,dUW/V^3)$. The case $U=0$ maps to $(0,0)$
  and $V=0$ gives $O$. Such a solution works over every completion.
* `quartic n B d obstruction m` excludes every solution modulo $m=p^k$
  with at least one of $U,V$ a unit. A local solution could be scaled
  to this form by dividing $U,V$ by their common power of $p$ and $W$
  by its square. The equation then forces $W$ to be integral.
  Python checks $(1,v)$ and $(u,1)$ with $p\mid u$ in the second chart.
  C examines all primitive pairs.

The 46 records contain 35 rational solutions and 11 obstructions.
For example, $n=2,B=16,d=2$ gives $W^2=2U^4+8V^4$. Primitive pairs
give $2,8,10$ modulo $16$, all nonsquares. The other obstructions use
moduli $16,27,125$. The search for small rational witnesses suffices
only because every missing class has a local contradiction. An unresolved
class stops verification.

## From the two quotients to rank

The rational points $(\pm n,0)$ map to $(0,0)$ under $\phi$.
Consequently $\ker\hat\phi=\phi(E[2])$ and we have an exact sequence
on rational points

$$
0\longrightarrow E'(\mathbb Q)/\phi E(\mathbb Q)
\xrightarrow{\hat\phi} E(\mathbb Q)/2E(\mathbb Q)
\longrightarrow E(\mathbb Q)/\hat\phi E'(\mathbb Q)
\longrightarrow 0.
$$

The orders in the first two numeric columns multiply to $2^{r+2}$
by finite generation and the four rational points killed by $2$.
Both isogeny Selmer groups have only globally represented classes.
The isogeny descent exact sequences therefore give
$\operatorname{Sha}(E)[\phi]=\operatorname{Sha}(E')[\hat\phi]=0$, where
$\operatorname{Sha}$ denotes the Shafarevich–Tate group. Thus an element
of $\operatorname{Sha}(E)[2]$ maps under $\phi$ to zero in
$\operatorname{Sha}(E')[\hat\phi]$ and lies in $\operatorname{Sha}(E)[\phi]=0$.
The full $2$-Selmer dimension is $r+2$ here. The **pure** $2$-Selmer
ranks, after accounting for rational two-torsion, are $0,0,0,1,1,1$.
This deduction uses no assumption on finiteness of $\operatorname{Sha}$.

The `descent n left right dimension rank N11 N19` record also gives two
good reduction counts. They are $12$ and $20$ for every row. Prime-to-$p$
torsion injects under good reduction at $p$. The other reduction excludes
each of the exceptional primes $11,19$, so the torsion order divides
$\gcd(12,20)=4$. Thus the only torsion points are $O,(0,0),(\pm n,0)$.

## Right triangles

For positive **ordered** legs $a,b$ and hypotenuse $c$ with $ab=2n$,
the correspondence is a bijection onto points with $x>n$ and $y>0$.

$$
x=\frac{n(a+c)}{b},\qquad y=\frac{2nx}{b},\qquad
(a,b,c)=\left(\frac{x^2-n^2}{y},\frac{2nx}{y},\frac{x^2+n^2}{y}\right).
$$

The zero ranks and torsion calculation exclude all such points for
$n=1,2,3$. A solution $X^4-Y^4=Z^2$ with $X>Y>0$ and $Z>0$ would
give $((X/Y)^2,XZ/Y^3)$ for $n=1$, also excluded.

| Area | $(a,b,c)$ | $(x,y)$ | $x(2P)$ |
|---:|---|---|---:|
| 5 | $(3/2,20/3,41/6)$ | $(25/4,75/8)$ | $1681/144$ |
| 6 | $(3,4,5)$ | $(12,36)$ | $25/4$ |
| 7 | $(35/12,24/5,337/60)$ | $(112/9,980/27)$ | $113569/14400$ |

Each `triangle` record stores $n$, three side numerators, their common
denominator, and three reduced numerator-denominator pairs for $x,y,x(2P)$.
Python doubles by the tangent slope. C computes
$x(2P)=(x^2+n^2)^2/(4y^2)$ in homogeneous coordinates.
Nonintegrality of each doubled abscissa independently proves infinite
order by Nagell–Lutz.
