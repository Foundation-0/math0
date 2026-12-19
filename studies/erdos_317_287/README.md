# Signs and gaps in sums of reciprocals

A prime power near the end of an interval sees very few terms of a
reciprocal sum. How much of the sum can we recover from what it sees?

For [Erdős 317, second question](https://www.erdosproblems.com/317)
the first digit at each prime determines whether a specified small
rational value is possible. For [Erdős 287](https://www.erdosproblems.com/287)
one prime can determine that a whole family of denominators must be
absent. If two consecutive denominators are absent, the gap condition
fails. Both questions remain open.

## Signed sums

Let $B(n)$ be the minimum nonzero absolute signed sum of the first $n$
reciprocals, allowing coefficients $-1,0,1$, multiplied by
$L_n=\operatorname{lcm}(1,\ldots,n)$.

* [A construction for every cutoff](SIGNED.md) gives necessary and sufficient
  prime tests for $B(n)=1$. It also constructs signs for every admissible
  scaled integer $u$ with $|u|/L_n\le 2H_{\lfloor\sqrt n\rfloor}-H_n$.
* [Counting distinct minima](DENSITY.md) gives upper density at most
  $6\alpha$ for $B(n)\le\exp(\alpha n)$ when $0<\alpha\le1/8$,
  with a further nontrivial bound through $\alpha<233/1830$.
* Through **2,000,000,000**, equality occurs precisely at $1,2,3,4$.
  In fact $B(n)>\sqrt n$ from $29$ through that cutoff.

The finite check extends the interval method in
[the earlier calculation through one billion](https://isitsolved.com/journal/2612.00600/a-density-one-lower-bound-for-signed-sums-of-reciprocals).
For a prime $n/2<p\le n$ every scaled sum is congruent to
$0$ or $\pm L_n/p$ modulo $p$. On a band ending at $v$ take the first
three primes $p<q<r$ above $v/2$ and start at $r$. They all remain in
the required interval. Compute each residue by multiplying the base
prime once at every prime power through the current cutoff, skipping
just the first occurrence of the chosen prime. At each change one
residue has distance from zero greater than $\lfloor\sqrt v\rfloor$.
A nonzero scaled sum in the zero class has magnitude at least the
prime itself, which also exceeds $\sqrt v$. The next band ends at
$r-1$. This covers the integers down to $1949$, overlapping the direct
checks through $2000$.

The certificate records each band as `[r, v, p, q, number of changes]`.
An independent count removes composites from the counts through each
floor quotient of $v$ and of $r-1$, then adds higher powers separately.
The small null compares actual equalities with the exact probability
$\prod_{n/2<p\le n}\min(2,p)/p$ for independent uniform residues.
Independence is only a model.

## Positive sums

[The gap argument](GAPS.md) gives an exact test for completing arbitrary
forced choices at one prime. It also excludes every largest denominator
$b\le 4\cdot10^{1096}$ for a sum of one with distinct denominators above one
and gaps at most two. The exact final endpoint is stored in
`chain.through_depth_five`. The two-multiple test alone covers
$b\le145235941862$ together with the small cases.

The second part of [the witness list](pairs.json) uses $2q^e+1$ as in
[Chen's prime-power chain](https://github.com/Usernames686/erdos-287-asymptotic-preprint/tree/46a0a033aaa06c6cfdde90d54b02e5c3a2d116e2/effective_main).
All intervals here are checked from the beginning. This calculation
does not rely on the proposed asymptotic reductions of
[Peng](https://hexagonmath.org/2612.00039v1) or
[Chen](https://doi.org/10.5281/zenodo.25079898).

## Replay

Run from this directory with Python 3.11 or later. The full sweep and
the two order checks on each large prime can take several minutes.

```sh
python3 -I -B verify.py | cmp - CERT.json
python3 -I -O -B verify.py | cmp - CERT.json
python3 -I -B -W error verify.py | cmp - CERT.json
```

`oracle.py` imports none of the implementations it checks. It enumerates
signed sums through $n=11$, computes the first failing prime directly
through $2000$, checks small partial assignments by rational enumeration,
and independently checks the chain. The full signed sweep uses one
residue implementation with a separate count of its events.
`mutations.py` requires each unmodified control to pass before testing
19 changes to signs, powers, lifts, endpoints and order conditions.
The total counts each constant interval once, each explicit verifier
comparison once and each rejected change once. Cross-checks are a subset
of the comparisons. The analytic proofs stand separately from these
finite computations.
