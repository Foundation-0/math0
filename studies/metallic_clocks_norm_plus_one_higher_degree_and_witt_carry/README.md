# Norm +1 metallic clocks, higher-degree gap laws, and prime-power Witt carry

This study determines the exact count of periodic states for greedy beta-transformations on rational meshes, across four settings.

| Pillar | Result |
|---|---|
| H1, norm +1 quadratic | $N_q=q^2+1$ and $F_q(n)=K(q,n)+1$ for all $m\ge3$, $q\ge1$, $n\ge1$ |
| H2, Tribonacci | $N_q=q^3+2[2\mid q]+\sum_L L(P_L^++P_L^-)$ with a four-gap graph |
| H2, Tetranacci at $q=1,2,3,4,5$ | $1,26,89,286,625$ |
| H3, prime-power Witt carry | $F_{p^2}(\pi)=p^{4-r}$ with rank classified at all primes |
| Part 4, rational scale | Denominator dichotomy; period-five witness at $3722/2705$ |

For norm +1 quadratic units the count is $q^2+1$, one more than the residue torus predicts, at every age. For the Tribonacci and Tetranacci constants the count exceeds $q^k$ by a signed correction built from a four-gap classification.

For norm $-1$ quadratic units the prime-power lift of the return map loses rank exactly at primes dividing the order discriminant. For rational scales a denominator dichotomy holds, with an explicit period-five counterexample at $3722/2705$.

[Manuscript](MANUSCRIPT.md)

## Replay

Run the following commands from the bundle directory on Linux. The scripts use the standard library and exact integer and rational arithmetic. Static checks reject floats, complex numbers, and bare assertions.

```sh
python3 -I -B verify_bundle.py --root . --check
python3 -I -O -B verify_bundle.py --root . --check
python3 -I -B -W error verify_bundle.py --root . --check
```

A full check verifies all eight hashes, replays the primary verifier, runs the independent oracle in both interpreter modes, and exercises the mutation and timeout controls. The check can read a sealed directory without write access.

```sh
python3 -I -B verify_bundle.py --root . --seal
```

Sealing regenerates the certificates from six source files and compares full standard and optimised replays before installing the seal. The receipt records observed wall times in integer nanoseconds. The manifest covers the other eight files. [Seal receipt](BUNDLE_RECEIPT.json)

## Verification scope

- [Primary verifier](verify_metallic_clocks.py) runs all four pillars: the norm +1 quadratic sweep over $3\le m\le18$, $1\le q\le32$, $1\le n\le48$; the Tribonacci and Tetranacci census with box certificate, gap pruning, and pair-defect formula; the prime-power carry classification over 54 primes and 24 values of $m$ with direct lift enumeration; and the rational denominator dichotomy with the period-five witness.

- [Independent oracle](independent_oracle.py) shares no code with the primary verifier. It re-derives the H1 fixed-point counts by direct torus enumeration and regenerates the full 19,571-row periodic-states table from the certified box bounds using an independent floor implementation.

The oracle also recomputes the H3 witnesses by matrix powering with squaring, and verifies the rational results by direct Fraction arithmetic.

- [Mutation suite](mutate_metallic_clocks.py) pairs each of fourteen semantic edits with its unmodified probe under standard and optimised execution. Alongside the probe pairs it checks certificate and manifest tampering, crash scoring, path guards, and the death of live descendants after a timeout.

Teardown blocks SIGTERM in the parent, sends SIGTERM to the process group, waits one grace second, then sends SIGKILL, and verifies that even a grandchild ignoring SIGTERM dies.

- [Certificates](CERTIFICATES.json) record the H1 row table, the H2 box bounds, gap pruning sizes, full census, the SHA-256 of the regenerated periodic-states table, the H3 witness table with carry ranks and Smith valuations, and the rational orbit data.
