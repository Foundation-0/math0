# Hilbert symbols and diagonal forms

Place lists start with `0` for the real place, then `2`, then the distinct
odd prime divisors of the original inputs in ascending order. Both verifiers
check primality and divide out every listed factor. This keeps primes that
disappear on removing squares. At any omitted prime every input is a unit
and the Hilbert symbol of two units is +1.

## Reciprocity (tag 40)

`[40,a,b,A,B,rows]` gives the signed squarefree parts $A,B$ of nonzero
integers $a,b$. A rational $m/n$ has the same square class as $mn$.
The Python function `hilbert(a,b,p)` also accepts `Fraction` inputs.

Each row is `[p,alpha,beta,u,v,s,t,w,sign]`. At finite places write
$A=p^\alpha u$ and $B=p^\beta v$. The record gives the unit residues
modulo $p$ for odd $p$, or modulo 8 at 2. Three bits determine
$\mathrm{sign}=(-1)^{s+t+w}$.

| Place | $s$ | $t$ | $w$ |
| --- | --- | --- | --- |
| Real | both inputs negative | 0 | 0 |
| 2 | $\epsilon(u)\epsilon(v)$ | $\alpha\omega(v)$ | $\beta\omega(u)$ |
| Odd $p$ | $\alpha\beta(p-1)/2$ | $\alpha L_p(v)$ | $\beta L_p(u)$ |

All entries are reduced modulo 2. Here $\epsilon(u)=(u-1)/2$,
$\omega(u)=(u^2-1)/8$ and $L_p(u)$ is 1 when Euler's criterion gives
$u^{(p-1)/2}=-1$ modulo $p$, otherwise 0. The real row stores zero
exponents and the two input signs in the unit columns. Each local sign
is checked separately before checking that their product is +1.
The 96 pairs contain 301 rows and cover every ordered pair of the eight
square classes over $\mathbb Q_2$. See
[MIT 18.782, Lecture 10](https://ocw.mit.edu/courses/18-782-introduction-to-arithmetic-geometry-fall-2013/196f7a627ae6d75ab009bbef96e7c8c9_MIT18_782F13_lec10.pdf).

## Isotropy (tag 41)

`[41,coefficients,solution,rows,obstructions]` represents
$Q(x)=\sum_i a_i x_i^2$ in dimensions 3, 4 and 5 with $0<|a_i|\le4095$.
A solution must have coprime coordinates of magnitude below $2^{55}$
and exact residual zero. The solution is empty exactly when some place
is obstructed. The corpus contains 12 ternary, 6 quaternary and 4 quinary
forms with 75 place rows, 11 primitive solutions and 11 obstructed forms.

Each row is `[p,hasse,det_square,ternary_sign,isotropic,mod_point]`.
The two flags are 0 or 1. The determinant is $D=\prod_i a_i$ and
$c_p=\prod_{i<j}(a_i,a_j)_p$ is the Hasse invariant. The verifiers
check $\prod_p c_p=1$ including infinity. At a finite place a square
has even order and a square unit residue modulo $p$ for odd $p$, or
unit residue 1 modulo 8 for $p=2$. These conditions also suffice.

Over the reals isotropy requires both signs. At finite places use the
following criteria from [Peters and Sterk, §§3.2–3.3](https://www-fourier.univ-grenoble-alpes.fr/~peters/Books/QuadraticForms/QuadForms.pdf#page=83).

* In dimension 3 the sign $(-a_1a_2,-a_1a_3)_p=c_p(-1,-D)_p$
  must be +1. This identity is checked also at infinity. Reciprocity
  makes the number of obstructed places even. Higher dimensions use
  zero in the ternary sign column.
* In dimension 4 isotropy holds if $D$ is a nonsquare or
  $c_p=(-1,-1)_p$. A single obstruction is possible.
* In dimension at least 5 every non-degenerate form is isotropic at
  every finite place. Hasse–Minkowski then gives Meyer's theorem for
  indefinite rational forms. The corpus tests the boundary in dimension 5.

At unlisted primes the same criteria give isotropy immediately. Each
finite row also supplies a nonzero vector modulo $p$ annihilating $Q$,
including at obstructed places. The real row uses `[]`. A singular
zero modulo $p$ can fail to lift. For example, $x^2+y^2-3z^2$ vanishes
at $(0,0,1)$ modulo 3, but reduction modulo 3 forces $3\mid x,y$
and the equation then forces $3\mid z$.

| Coefficients | Exact obstruction set |
| --- | --- |
| $(1,1,-3)$ or $(1,-2,-3)$ | $\{2,3\}$ |
| $(1,1,1)$ | $\{\infty,2\}$ |
| $(3,4,-5)$ | $\{3,5\}$ |
| $(1,1,-231)$ | $\{2,3,7,11\}$ |
| $(1,1,-7,-7)$ | $\{2,7\}$ |
| $(1,1,1,-7)$ | $\{2\}$ |

For $(3,4,-5)$ the dyadic symbol is $(-3,15)_2=+1$, since both units
are odd and $-3\equiv1\pmod4$. Appending a fifth coefficient 1 to
$(1,1,-7,-7)$ yields a primitive zero $(1,2,1,1,3)$.
