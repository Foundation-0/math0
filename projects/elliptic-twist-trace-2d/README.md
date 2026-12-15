# Elliptic twists and two-dimensional traces

Author — Ahraz Arifuddin

[EllipticTwistTrace2D.lean](lean/EllipticTwistTrace2D.lean) imports only
`Init` in Lean 4.36.0. The matrix identities hold over the integers.
The rational witnesses and finite prime lists use exact kernel computation.

## Trace identities

For integer matrices of size two, write $t(g)$ for the trace and $D(g)$
for the determinant. Multiplying $h+\operatorname{adj}(h)=t(h)I$ by $g$
and taking traces gives

$$t(g)t(h)=t(gh)+t(g\operatorname{adj}(h)).$$

The identity matrix in both slots rules out a minus sign. The theorem
`trace_inverse` clears denominators when $h h'=dI$. Cayley–Hamilton gives
$t(g^{n+2})=t(g)t(g^{n+1})-D(g)t(g^n)$ for every natural number $n$.
Pairing $gh$ with $hg$ in the trace identity and reducing the square terms
gives the Fricke–Vogt formula

$$
t(gh\operatorname{adj}(g)\operatorname{adj}(h))
=D(h)t(g)^2+D(g)t(h)^2+t(gh)^2-t(g)t(h)t(gh)-2D(g)D(h).
$$

Setting both determinants to one gives the Markoff–Fricke relation.
For the companion matrix with rows $(a,-p)$ and $(1,0)$,
`frobenius_bridge` proves that its trace, determinant and square trace
are $a$, $p$ and $a^2-2p$.

## Rational points

The equations use $y^2=x^3+Ax+B$. Each row checks the curve equation,
the slope equation and both coordinates of the sum by cross multiplication.

| Curve $(A,B)$ | Operation | Slope | Result |
| --- | --- | --- | --- |
| $(-25,0)$ | Double $P=(25/4,75/8)$ | $59/12$ | $(1681/144,-62279/1728)$ |
| $(-25,0)$ | Add $2P$ and $P$ | $-78479/9372$ | $(127351225/2439844,1430549626725/3811036328)$ |
| $(-73008,18032976)$ | Double $Q=(537/4,-26109/8)$ | $11223/3868$ | $(-3891186615/14961424,255081532234437/57870788032)$ |

The discriminants are $1000000$ and $-2^{12}3^{12}11\cdot13^6$.
Both starting points have reduced x-coordinate denominator four.
Lean verifies these arithmetic certificates. The inference of infinite
order uses the Nagell–Lutz theorem externally. The Level-32 witness also
gives the right triangle $(3/2,20/3,41/6)$ of area five.

## Finite fields

`countE` enumerates affine residue pairs and adds the point at infinity.
`traceE` subtracts this count from $p+1$. The Legendre symbol uses a separate
square-root count. For every prime in each row, Lean checks
$a_p(E_d)=(d/p)a_p(E)$ and $a_p^2\le 4p$ for both curves.

| Level | Base $(A,B)$ | Twist $d$ | Primes |
| --- | --- | --- | --- |
| 32 | $(-1,0)$ | 5 | 3, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47 |
| 11 | $(-432,8208)$ | 13 | 5, 7, 17, 19, 23, 29, 31, 37, 41, 43, 47 |

Both Level-32 traces vanish at the eight listed primes congruent to three
modulo four. Lean derives the degree-two trace polynomial. The Python
verifier independently counts points over the quadratic extensions for
the Level-32 base curve and checks the predicted counts.

## Reproduction

Run from this directory. Each Python invocation performs 63,120 checks
and regenerates [the certificate](ELLIPTIC_TWIST_TRACE_CERT.json).

```sh
python3 -I -B verify_elliptic_twist_trace.py
python3 -I -O -B verify_elliptic_twist_trace.py
python3 -I -B -W error verify_elliptic_twist_trace.py
sha256sum -c SHA256SUMS
cd lean
flock /tmp/lean_build.lock lake build
flock /tmp/lean_build.lock lake env "$HOME/.local/bin/leanchecker" --fresh EllipticTwistTrace2D
```

To inspect the dependencies of all 92 theorems, continue in the same
directory. Each line should end with `does not depend on any axioms`.

```sh
check=$(mktemp --suffix=.lean)
awk '
  BEGIN { print "import EllipticTwistTrace2D" }
  /^namespace / { ns = ns $2 "." }
  /^end Arithmetic/ { ns = "EllipticTwistTrace2D." }
  /^theorem / { print "#print axioms " ns $2 }
' EllipticTwistTrace2D.lean > "$check"
lake env lean "$check"
rm "$check"
```
