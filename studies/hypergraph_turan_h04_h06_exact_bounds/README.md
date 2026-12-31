# Two exact bounds for 3-uniform hypergraphs

This study reproduces a classical finite upper bound for 3-graphs that avoid three edges on four vertices and verifies the known best limiting density of an iterated construction that avoids the tight five-cycle. The [manuscript](MANUSCRIPT.md) gives the proofs and places them in the literature.

| Forbidden 3-graph | Self-contained verification |
| ----------------- | ------------------ |
| $K_4^{(3)-}$ | At most $\lfloor n^2(n-1)/18\rfloor$ edges, with equality at $n=3,4,5,6$. The limiting upper bound from this argument is $1/3$. |
| Tight $C_5^{(3)}$ | The Mubayi–Rödl recursive $AAB$ family has optimal limiting density $2\sqrt{3}-3$, with unique optimal constant recursive weight $(\sqrt{3}-1)/2$. |

The two results are known; no priority is claimed. The unrestricted tight-cycle equality appears in Graham’s November preprint and Dvořák–Lidický–Pfender–Volec’s December preprint (linked in the manuscript); their proofs are not verified or used here. The upper bound in Part II is restricted to the recursive family.

The legacy `flag_gap` field checks arithmetic on a fixed unsourced constant, not a flag-algebra bound. The corresponding flag sampling fixtures are not proof certificates for either theorem.

## Run the checks

Use Python 3.10 or later on Linux. The programs use the standard library. From this directory, run the complete check and verify the eight checksums.

```sh
PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_bundle.py --check
sha256sum -c SHA256SUMS.txt
```

Exit codes: `0` pass, `2` MATH-REJECT (a mathematical check failed), `3` CERTIFICATE-REJECT (certificate mismatch or bad encoding), `4` GUARD-REJECT (path, manifest or exactness guard), `5` TIMEOUT (a child exceeded its time limit).

The [certificate data](CERTIFICATES.json) gives explicit edges, recursive partition sizes, and exact rational densities. Both programs recompute the data before comparing it. The [primary verifier](verify_hypergraph_bounds.py) follows the proof identities. The [independent oracle](independent_oracle.py) uses a separate four-set scan, a five-vertex permutation test, and a direct recurrence for integer edge counts.

The [mutation suite](mutate_hypergraph_bounds.py) runs both engines on 52 source mutations in pure-math mode, each pair injecting the same mathematical error into both engines. It also tests 19 altered certificates (including BOM and UTF-16 encodings), 24 deliberate crashes, and agreement between normal and `-O` runs.

The [bundle verifier](verify_bundle.py) checks paths, exact arithmetic rules, and the file manifest. The [machine receipt](BUNDLE_RECEIPT.json) gives the reproducible counts and stdout digest; its theorem entries are manuscript claims, not machine-derived results.

To run the mathematical checks alone, use these commands.

```sh
python3 -I -B verify_hypergraph_bounds.py --pure-math
python3 -I -B independent_oracle.py --pure-math
```

To regenerate the machine receipt and manifest after editing the study, run `python3 -I -B verify_bundle.py --write`. Verification creates temporary copies outside the bundle and works with a read-only bundle directory.

## Certificate rows

The vertex labels start at zero. A `witnesses` row gives $n$, the edge list, the sum of squared codegrees and the sum of squared differences. Each `recursive_examples` row gives $n$, the numerator and denominator of the split ratio, the depth limit, the list of $(|A|,|B|)$ pairs, the edge count and the density.

A null depth limit stops when fewer than three vertices remain. The `convergents` rows give the convergent numerator and denominator, the recursive weight, its ideal density, the depth, $n$, the list of part sizes, the integer edge count and the lower estimate $6M/n^3$. Fractions are written as reduced rational strings.
