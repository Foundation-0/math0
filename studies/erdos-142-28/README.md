# Progression-free sets and delayed additive bases

How much does a single missing direction cost? For a four-term progression in $(\mathbb Z/4\mathbb Z)^5$, two parity fibres must realise the same shift. On an integer interval a missing point in an otherwise complete residue class forces transversal points at distances divisible by the possible steps. The two descriptions give different bounds for variants of [Erdős 142](https://www.erdosproblems.com/142).

For [Erdős 28](https://www.erdosproblems.com/28) the starting point of coverage matters. A basis can hide many small sums below that point. The question here is how far it can then keep every ordered count between one and a fixed cap.

| Setting | Result | Proof |
|---|---|---|
| Four distinct terms in $(\mathbb Z/4\mathbb Z)^5$ | $424\le r_4\le450$. At most 24 parity fibres admit separating characters. The maximum with 24 such fibres is 424. | [Classification and counting](fibres.md) |
| Prime length $p$, $K=\lceil\log_2 p\rceil\ge256$ | $r_p(p(p-1)+s)=(p-1)^2$ for $0\le s\le 1+\lfloor p/(2^{22}K^2)\rfloor$. There is also a finite criterion, with examples starting at $p=173$ for excess three. | [Transversals and multiplicities](transversals.md) |
| Ordered cap $4\le B\le7$ on $[m,N]$ only | The largest attainable $N$ has order $(m+1)^2$. With cap four and start 13 or 14 the unique extremal prefix ends at 115. | [Construction, explicit bounds and exact tables](horizons.md) · [Upper bound through seven](moments.md) |
| Upper Abel density of missing sums | Density at most $4749368159/750000000000$ forces limsup at least eight. The analogous threshold for six is $123888868159/500000000000$. | [Degree-eight moment certificate](moments.md) |

These are research proofs submitted for review. They leave both the fixed-length asymptotic formula and unboundedness for arbitrary asymptotic bases open. The density calculation improves constants in Hesse's method. The conclusion of eight for cofinite coverage is hers. Each note gives the specific prior results used and distinguishes the statements proved here.

## Reproduction

From this directory run the following with Python 3.11 or later. No installation or network access is needed.

```sh
python3 -I -B verify.py
python3 -I -O -B verify.py
python3 -I -B -W error verify.py
```

Each command prints the same JSON, which is committed as [expected.json](expected.json). The [erdos-142-28-ci workflow](../../.github/workflows/erdos-142-28-ci.yml) runs the three commands on Python 3.11, 3.12 and 3.13 and compares each output byte for byte with it. The [driver](verify.py) compares four independently implemented programs running in separate interpreters. The only shared numerical input file is [the five moment rows](rows.json).

* [Fibre equations](fibres.py) and [exact cover](normal_oracle.py) classify the omissions, count compatible assignments and test completions.
* [Binary decisions](horizons.py) and [successive elements](horizon_oracle.py) enumerate 25 finite cases with their extremal support counts.
* [Power sums](moments.py) and [polarisation](moment_oracle.py) compute the squared means and all 44 nonzero coefficients as fractions.
* [Supporting calculations](checks.py) and [independent counts](aux_oracle.py) compare the Clebsch bounds, Sidon sums, small transversal counts and least common multiples. The driver also checks arithmetic inequalities and rejects 17 altered inputs. For instance, changing the tail offset preserves its spacing and Sidon property but can destroy the cap.

The finite searches are part of the proofs of the five-dimensional and small-horizon results. The general interval and analytic estimates are proved in the notes. The computations test their constants and examples.
