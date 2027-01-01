# Reproducibility receipt for Finite defects and the price of positivity

## Contents and scope

The [monograph](ARITHMETIC_MOTIVES_TENSOR_OBSTRUCTION_MONOGRAPH.md) proves a finite rational theorem. At every level the number of unavoidable observations equals the rank of the unseen charge plus the negative index on its kernel. A single adapted list attains all the price bounds when the final silent space is safe.

The [structural review](RECURSIVE_WHY_PEEL_MATH_MONOGRAPH.md) and [adversarial audit](MATH_MONOGRAPH_ADVERSARIAL_AUDIT.md) record the hypotheses and limits.

The six studies in the bibliography passed their supplied strict SHA256 checks, 41 entries in total. The bibliography identifies the studies by title and section. The audit records the source lines. Neither executable reads the studies.

| Realisation | Matched failure and control |
|---|---|
| Labelled legs | The reversed unit jumps have defect one and their upward-first ordering has defect zero. |
| Graded images | The rank four surface has perfect image tests but ambient middle defect one. Enlarging the image fills it. |
| Finite Weil form | The reciprocal quartic gives $7/2,-9/4$ and a square of $-36$. Replacing the first trace three by two puts all nodes on the circle. |
| Tensor flips | Two independent relations exhaust the linear ambiguity. A repeated pair is isolated. One extra copy of the unit term enables a path. |

Each minimality statement uses its own class in §§4 to 7. The four specified maps of §8 give profiles $(2,1,0)$, $(2,2,1)$ and $(2,2,1,0)$ with respective outcomes four, infeasible and eight. **NO_FORCED_LINK** applies throughout. These finite results make no claim to resolve global conjectures or determine an asymptotic multiplication exponent.

## Exact runs

Both scripts ran with Python 3.14.8. Each of the six runs started in a fresh temporary directory containing just the selected script. Each process returned zero. Standard output was compared byte for byte across modes **within each script**. Each directory still contained only the selected file after execution. PYCACHE=0.

| Script | Modes passed | Standard output | Standard error per run |
|---|---|---|---|
| [Primary](verify_math_unification_monograph.py) | 3 of 3 | 299 B | 0 B |
| [Independent](verify_math_unification_monograph_independent.py) | 3 of 3 | 375 B | 0 B |

The SHA256 digests of the output streams, including their final newlines, are

```text
e662f949bdd266eb0b0336ff972ba678347cf5dac052a998d6f8b080237ff5df  primary.stdout
2c213efc6adcef7815541a434d808476fad08e7a4247cb444abfb1c4f055b8bc  independent.stdout
```

The primary program constructs rational extremisers by congruence, checks the lower certificates by leading minors and the upper certificates by all principal minors. Its output is

```text
obstruction duality  34853
labelled modifications  8830
graded images  737
finite Weil and Li  4326
tensor invariants  988
joint pullback  364
profiles  (2,1,0) cost 4  (2,2,1) infeasible  (2,2,1,0) cost 8
PASS  50098 checks  26 mutations rejected
4 realisations  4 minimal failures  NO_FORCED_LINK
```

Counts are successful checks, including checks of expected mutation diagnostics. The 26 built-in mutations include an inadmissible cheap row, a wrong negative subspace, a fractional jump, an unsigned primitive, a broken reflection and a one-sided shear. Eight additional in-memory source changes under optimisation were rejected separately.

They replaced the sum of the two losses by their maximum, removed a border block, suppressed prefix heights, reversed the surface sign, changed the Li denominator, reversed a shear sign, corrupted a signed relation and substituted the ineffective cheap test. These eight are excluded from the printed count.

The independent implementation uses determinant polynomials and a separate search over 5,832 plane cases. Its different method, checks and nine external mutations are described in the audit. Neither enumeration substitutes for the universal proof.

## Replay

From the directory containing the release, verify the seven distributed files listed in the manifest and then run each script in isolation. The manifest excludes itself. The commands below leave the temporary run directories available for inspection.

```sh
set -eu
sha256sum --check --strict SHA256SUMS.txt
for script in verify_math_unification_monograph.py verify_math_unification_monograph_independent.py
do
    work=$(mktemp -d)
    cp "$script" "$work/"
    (
        cd "$work"
        test ! -e refs
        python3 -I -B "$script" >base.out 2>base.err
        python3 -I -O -B "$script" >optimised.out 2>optimised.err
        python3 -I -B -W error "$script" >warnings.out 2>warnings.err
        cmp base.out optimised.out
        cmp base.out warnings.out
        test ! -s base.err
        test ! -s optimised.err
        test ! -s warnings.err
        test -z "$(find . -name '__pycache__' -o -name '*.pyc')"
        wc -c *.out *.err
        sha256sum base.out
    )
done
```
