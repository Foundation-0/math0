# Two sharp prime-indexed Egyptian fraction threshold families

For positive integers $n$, let $M(n)$ be the least $z$ among triples
$1\le x<y<z$ satisfying
$\frac1x+\frac1y+\frac1z=\frac3n$, when such triples exist.

For every prime $p>7$,

$$
M(p(p-2))=p(p-1),\qquad M(2p(p-1))=p(2p-1).
$$

More generally, if $p>3$ is prime, $t\ge2$ and neither $2t$ nor $2t-3$
is divisible by $p$, every representation of $3/(pt)$ has
$z\ge pt+p$. The Lean theorem `barrier` states this bound on any cap
$N$ admitting a representation. The theorem `sharp` proves that the cap
admits a representation if and only if $N\ge pt+p$ when
$t+2=p$ or $t+2=2p$.

## Proof

Clearing denominators gives
$n(xy+xz+yz)=3xyz$. The identity

$$
(x+y+z)(xy+xz+yz)-9xyz
=(y-x)^2z+(z-y)^2x+(z-x)^2y
$$

forces $x+y+z\ge3pt$ when $n=pt$. If $z<pt+p$, the only possible
multiples of $p$ among $x,y,z$ are $pt-p$ and $pt$, and neither can be
$z$. Primality forces one of $x,y$ to be divisible by $p$. Cancelling one
factor of $p$ in the representation equation forces the other to be
divisible as well, because the remaining coefficient is either $2t$ or
$2t-3$ modulo $p$. The distinct multiples then give
$x+y+z<3pt$, a contradiction.

For $n=p(p-2)$, the triple $(n-p+2,n,n+p)$ attains the bound.
For $n=2p(p-1)$, the triple $(n-p+1,n,n+p)$ attains it.
For example, the prime restriction is essential to the general claim:
at $p=9$, $(55,66,70)$ represents $3/63$ with $70<72$.

The oracle independently enumerates $z>n$ and
$\lceil nz/(3z-2n)\rceil\le x<n$, solving for $y$ by exact integer
division. It checks the explicit witnesses with rational arithmetic,
searches for the least attainable cap, and tests the general obstruction
and composite controls.

Publication priority remains unconfirmed.

## Verification

An `Init`-only Lean 4.36.0 proof compiled with warnings treated as errors and passed kernel replay in both ordinary and fresh environments. Both theorems depend on exactly `propext`, `Classical.choice` and `Quot.sound`. Source audit found zero proof placeholders, custom axiom declarations or native decision calls. The Python oracle contains zero assertion statements and uses exact arithmetic throughout. All three execution modes produced identical successful output. Checks cover 182 threshold instances, 1,785 general obstruction instances and three composite counterexamples per execution.

Run the following from the study directory with Lean 4.36.0 and Python 3.

```sh
set -e
build_dir=$(mktemp -d)
export LEAN_PATH="$build_dir"
lean -DwarningAsError=true -o "$build_dir/ThreeTermEgyptianFractions.olean" ThreeTermEgyptianFractions.lean
lean -DwarningAsError=true AxiomAudit.lean
leanchecker -v ThreeTermEgyptianFractions
leanchecker --fresh ThreeTermEgyptianFractions
python3 -I -B verify.py
python3 -I -O -B verify.py
python3 -I -B -W error verify.py
sha256sum -c SHA256SUMS
```
