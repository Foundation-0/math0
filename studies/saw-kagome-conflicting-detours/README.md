# Kagome connective constant: certified upper bound from conflicting detours

This study certifies $\mu \le 16033823/6250000 = 2.56541168$ for the connective
constant $\mu$ of the Kagome lattice, the growth rate of its self-avoiding
walks. The best rigorous upper bound located before this work is
$g(h) = (h+\sqrt{h^2+4h})/2 \approx 2.5674465$, built from the exact honeycomb
constant $h = \sqrt{2+\sqrt2}$. The improvement exceeds $0.00203482$.

Two independent verifiers shipped here recheck every inequality, and a mutation
suite kills all 110 injected faults with zero survivors.

## Result

| Lattice | Certified upper bound | Decimal | Best previous located | Status |
|---|---:|---:|---:|---|
| Kagome | $16033823/6250000$ | $2.56541168$ | $g(h) \approx 2.5674465$ | N1 |
| Honeycomb, sanity check | $748243567/400000000$ | $1.8706089175$ | $h=\sqrt{2+\sqrt2}$, exact | N0 |

N1 marks a strict improvement over the best located benchmark. N0 marks a
check that confirms known mathematics rather than improving it. No N2 claim,
meaning external confirmation, is made.

The [full report](REPORT.md) gives the proofs and the
[prior art survey](PRIOR_ART_SAW_CONNECTIVE.md) lists the benchmarks, including
later postings that supersede our separate direct automaton tests on the cubic
and triangular lattices.

## How the bound works

Kagome is the line graph of the honeycomb lattice, so a Kagome walk is a
sequence of distinct honeycomb edges with successive edges incident. Recording
the shared vertex of each successive pair gives a honeycomb walk, called the
spine. At an internal spine vertex the walk can continue directly or detour
through the third edge.

Two nonconsecutive adjacent spine vertices share that third edge, so their
detours conflict and cannot both be taken. Weighting each Kagome step by $x$
and each conflicting pair by the reduced factor $a = (1+2x)/(1+x)^2 < 1$ turns
the walk count into a weighted sum over honeycomb spines.

A finite transfer matrix with $553{,}991$ states bounds that sum, and a Hölder
inequality with exponent $r = 12$ converts the spine bound into the Kagome
bound. The constant in $D \le C+4$, which absorbs endpoint contacts, is sharp
and first attained at spine length $m = 16$.

## Contents

| File | Role |
|---|---|
| `REPORT.md` | Proofs, comparisons, verification record |
| `PRIOR_ART_SAW_CONNECTIVE.md` | Survey of published and posted bounds |
| `verify_kagome_saw.py` | Primary verifier, exact integer arithmetic |
| `independent_kagome_recheck.py` | Second verifier, zero shared code |
| `mutate_kagome_saw.py` | Mutation suite, 110 faults, 0 survivors |
| `certificates/bounds.json` | Exact integer parameters |
| `certificates/honeycomb.v`, `certificates/kagome.v` | Weight vectors |
| `verification.txt` | Captured primary verifier output |
| `independent_verification.txt` | Captured independent output |
| `mutation_audit.txt` | Captured mutation suite output |
| `SHA256SUMS` | Sealed hashes of every file above |

## Reproduction

CPU only, Python 3 standard library, no network access:

```sh
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
sha256sum -c SHA256SUMS
python3 -I -B verify_kagome_saw.py
python3 -I -O -B verify_kagome_saw.py
python3 -I -B -W error verify_kagome_saw.py
python3 -I -B independent_kagome_recheck.py
python3 -I -B mutate_kagome_saw.py
python3 -I -B verify_kagome_saw.py --check-sha256
```

The three flag combinations print byte-identical output, captured in
`verification.txt`. Together the verifiers check
$553{,}991 \times 2 = 1{,}107{,}982$ row inequalities, all strict, plus
brute-force walk counts through length 11 on Kagome, the sharpness of
$D \le C+4$ through spine length 18, and Hölder and tilted-sum inequalities
through spine length 18.
