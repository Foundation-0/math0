The dyadic Haar transform preserves centered energy exactly. The 24-cell
matches all uniform moments on $S^3$ through degree 5 and fails at 6.
The 600-cell matches through degree 11 and fails at 12.

## Haar normalization

On a block of length $2^{j+1}$, let $d_{j,k}$ be the left mean minus
the right mean and $E_j=2^j\sum_k d_{j,k}^2$. Then

$$\sum_i (x_i-\bar x)^2=\tfrac12\sum_j E_j.$$

Lean proves the bilinear two-sample identity and inducts on a balanced
tree of arbitrary depth. For $N$ integer samples with sum $S$, the tree
stores $N\sum_i x_i^2-S^2$ as its detail budget. Each merge doubles the
two child budgets and adds the squared difference of their sums. A common
denominator extends the identity to rational samples by homogeneity.

For the power-law profile $E_j=2^{j(\alpha-1)}$, one step toward
coarser scales multiplies energy by $2^{\alpha-1}$. One step toward
higher frequencies multiplies it by $2^{1-\alpha}$. Both ratios equal
one for pink noise. The mean energy per coefficient grows by $2^\alpha$
toward coarser scales. Lean expresses these relations by cross multiplication
with $p/q=2^\alpha$ for positive integers $p,q$.

Both implementations check the actual 128-sample syntheses at
$\alpha=0,1,2$ and verify $2E'_j=E_{j+1}$ after pair averaging.
The ramp has ratio 4. These deterministic laws do not infer a stochastic
spectrum or characterize smoothness.

## Spherical moments

For nonnegative integer exponents $2a_i$ with $\sum_i a_i=k$, the
uniform target is

$$\frac{\prod_{i=1}^4 (2a_i-1)!!}{\prod_{r=0}^{k-1}(4+2r)}.$$

Empty products equal one. Any odd exponent gives zero by reflection.
Lean checks the algebraic moment criterion against this formula, with
no formalization of integration. It enumerates all ordered exponent
quadruples, using independent signs and squared coordinates in sixteenths.
It checks orbit sizes, distinctness and unit norms. Python evaluates
each monomial directly on signed vertices.

The 24-cell uses the permutations of $(\pm1,\pm1,0,0)/\sqrt2$.
Lean also checks the Hurwitz realization of eight axis points and sixteen
half-cube corners. The 600-cell adds the 96 even permutations with
independent signs of $(\varphi,1,\varphi^{-1},0)/2$,
where $\varphi=(1+\sqrt5)/2$. Lean uses integer pairs for numerators
in $\mathbb Z[\sqrt5]$ and clears denominators. Python uses rational pairs.

For $W_{2k}=N^{-2}\sum_{u,v}(u\cdot v)^{2k}$, Lean sums squared
monomial sums with multinomial weights. Python sums ordered pairs directly.

| Frame | First failing degree | Frame potential | Uniform target | Excess |
| --- | ---: | ---: | ---: | ---: |
| 24-cell | 6 | 3/32 | 5/64 | 1/64 |
| 600-cell | 12 | 133/4096 | 33/1024 | 1/4096 |

The coordinate witnesses are $\langle x_1^6\rangle=1/16$ for the
24-cell and $\langle x_1^{12}\rangle=133/4096$ for the 600-cell.
Sharpness concerns these configurations. Repeating the signed axes to
match either cardinality preserves $W_2=1/4$ but gives fourth-order
excess $1/8$. Concentrating on one axis gives second-order excess $3/4$.
Python also tests the Gram identity and 15 rational clouds.

## Reproduce from the repository root

Lean 4.36.0 imports only Init. The checker command assumes a leanchecker
executable at the indicated path. Python uses only the standard library
and hashes the sorted JSON certificate in memory.

```sh
flock /tmp/lean_build.lock bash -lc 'cd studies/haar-spherical-designs/lean && lake build && lake env "$HOME/.local/bin/leanchecker" --fresh HaarSphericalDesigns && lake env lean VerifyAxioms.lean'
cd studies/haar-spherical-designs
python3 -I -B verify_haar_spherical_designs.py
python3 -I -O -B verify_haar_spherical_designs.py
python3 -I -B -W error verify_haar_spherical_designs.py
sha256sum -c SHA256SUMS
```

Each Python run reports 1,540 checks, zero failures and digest
`ca596f372408a1f2f9af274a8deff0713ce59a36172049dbd10d2cc4449b9143`.
