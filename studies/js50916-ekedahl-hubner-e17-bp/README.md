# Js50916 standalone elementary algebra study

The study proves 47 public Lean theorems and supplies finite Python corroboration. It makes no external model, historical correction, or novelty claim.

## What is proved

1. For the stipulated matrices F=I, V=d=pI modulo p², the displayed modular equalities, nonzero torsion witness and separate noncommuting shears are checked. The matrices do not establish a Raynaud-ring model: dF ≠ pFd is proved, and no standard Ekedahl relation system is claimed. The two vanishing products are modular arithmetic; shears are separate examples.
2. Universal factorization and compositeness for the defined sequence p(d)=3·2^(2d−1)·d·d! with d≥1.
3. The recursively defined product lagCount(n+1)=(2^(n+1)+1)lagCount(n), starting with 1, has initial values 3,15,135,2295, is odd and divisible by 3 for n≥1. No Lagrangian subspace or counting correspondence is defined. The polarization-labelled statements are literal product and square arithmetic (8 and 64), not geometric obstructions.
4. The Brown-Peterson-labelled floor/degree sums satisfy the stated identity and upper bound for every integer p≥2, not only primes. The truncation-labelled witness compares stipulated literal exponents 3 and 4 only; no printed statement, power chain or erratum is established.
5. Standalone rational facts under their hypotheses: denominator positivity, substitution, a cleared inequality varying Y1, symmetry under exchanging indices 1 and 2, envelope inequalities, and c≤a1+a2+c for nonnegative a1,a2. No external shape coefficient or estimate is defined.

## Attribution and scope

Ekedahl/Raynaud-ring, Lagrangian/polarization, Brown-Peterson and Hubner labels are inherited identifiers, not verified source citations; the sequence labelled pSeq has no supplied antecedent either. No exact author/title/statement or version is provided, so no source correspondence or priority is claimed. The Python grids are finite arithmetic corroboration only.

## Files

- `Js50916Core.lean` contains the proofs using only the Lean Init prelude.
- `check_axioms.lean` prints the axioms used by each public theorem.
- `verify_js50916_ekedahl_hubner.py` repeats the arithmetic with integers and rational numbers. It uses no float values and no bare assertions.
- `lean-toolchain` selects Lean 4.37.1.
- `SHA256SUMS.txt` records the file hashes.

## Validation

The independent reviewer replayed Lean compilation, fresh checker and the public axiom report at the original head. The uncached transitive audit and prose gate were author-reported and not independently replayed.

The Python checker passed 14,464 checks in all three requested modes. Their standard output was byte-identical with SHA256 `61122983072c95e8369eaab19d353494e7318720d85e868703d95582c34a4592`.

Run the arithmetic checker from any directory:

```bash
python3 -I -B verify_js50916_ekedahl_hubner.py
python3 -I -O -B verify_js50916_ekedahl_hubner.py
python3 -I -B -W error verify_js50916_ekedahl_hubner.py
```

Run the axiom report after placing `Js50916Core.olean` on `LEAN_PATH`:

```bash
LEAN_PATH=/tmp lean check_axioms.lean
```
