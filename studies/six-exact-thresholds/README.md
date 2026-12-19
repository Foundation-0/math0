# How many sites does one more minimum cost?

With five equal charges one can get three strict local minima. With six one can get four, and with seven one can get five. I wanted to understand why that difference of two kept appearing. There is a construction in which it literally counts triangles. Three consecutive sites enclose one well and two of them participate in the next triangle.

For every $N\ge3$ and every $\alpha\ge7/4$ a strictly convex integer $N$-gon with unit charges can have **at least $N-2$ strict local minima** of $\sum |z-a|^{-\alpha}$. For each fixed $N$ this also holds for sufficiently small positive exponents, by a different argument. Eight and nine sites give six and seven wells respectively at exponents one and two.

In the scalar disk problem the last integer turned on a related question of what had been left out of a count. I had kept the signs in one part of the disk and discarded them in the other. Retaining both excludes 555 middle atoms. Together with the interior construction this gives **dimension 558 at both orders nine and ten**, at and just below radius one half.

| Question | Established here | Remaining question |
|---|---|---|
| Planar charges | Two all-size ranges and 26 further rational enclosures | The intermediate range for arbitrary size and the optimal multiplicity |
| Scalar disk | 558 at orders 9 and 10, at least 2195 from order 11 | Attainment at the next even constraint |
| Connected swaps | Maximum 34 on eight states, six indefinite path constructions, branching ties at five and six | Universal upper bound and equality cases |
| Trifferent codes | $T(5),T(6),T(7)=10,13,16$. A 21-set at length eight must have every column balanced. Leading coefficient 2 for the partition and projection bound | $T(8)=20$ or 21, and sharpness for the fourth moment itself |
| Carry congruences | Two digits and the height correction explain all 49 exceptions in 75,791 pairs through 1,000 | Distribution beyond the checked primes |
| Riesz and grounded Hessians | A two-block law for arbitrary multiplicity and a scalar threshold for one negative edge | Equality with variable projected lengths |

Read the [second proofs](SECOND_PROOFS.md) for the four new results, the [first proofs](PROOFS.md) for the six starting arguments and the [record of changes](SESSION_TIMELINE.md) for the successive bounds. [Evidence and scope](FINDINGS.md), [proof dependencies](FORMALIZATION_SPEC.md), [checks that changed the argument](SELF_METAREFLECTION.md) and [open questions](FUTURE_BACK_UNLOCKS.md) distinguish the finite checks from the general arguments.

## Reproduce the finite calculations

Use Bash and Python 3.11 or later with the standard library. Run from this directory. The punctured code enumerations take several minutes. The first verifier compares the reconstructed bytes to `CERT.json`. The second prints its full reconstruction for comparison with `SECOND_CERT.json`. Neither writes into the study.

```sh
set -euo pipefail
sha256sum -c SHA256SUMS
for mode in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 $mode verify.py
  python3 $mode verify_second.py | cmp - SECOND_CERT.json
  sha256sum -c SHA256SUMS
done
```

The two certificates are separate so that the original bounds can still be reproduced. Integers have arbitrary precision and rational outputs use fraction strings. The [workflow](../../.github/workflows/six-exact-thresholds-ci.yml) repeats the comparisons on three Python versions.
