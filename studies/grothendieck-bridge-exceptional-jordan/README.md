# What survives passage to numerical data? Integral lattices, four point positivity and the Albert cubic

This study tests when a numerical measurement determines an invariant. It presents six written mathematical arguments with finite exact-arithmetic checks: truncated indices recover elementary divisors for lattice modifications, divided power comparisons give simultaneous Smith defects, an averaged four point law passes Hodge-Riemann feasibility at (7, 30, 75) while a subset obstruction blocks the proposed spectrum, 84 readings of the Albert cubic determine the squared Glennie invariant globally, and exactly 51 primitive rays span a 27-dimensional cone with 196608 facets.

The accompanying programs check finite identities, ranks, counts and determinants: 143 named checks, 212 mutation kills, standard library only, no floating point.

## Results

- **Theorem 1 (lattices and closing maps).** For an integral map between based free modules over a discrete valuation ring, the truncated index sequence recovers the full elementary divisor partition. Superadditivity and determinant identities hold for composed legs, with explicit formulas for kernel heights and image indices.

- **Theorem 2 (completeness of type).** Under independent changes of the two integral bases, the full Smith type is a complete invariant. With target fixed, the image lattice is complete for injective square maps up to source change. A closing map can make even all image lattices insufficient.

- **Theorem 3 (integral comparison and motive).** For divided powers tensored with cyclotomic group algebras, the comparison map has explicit elementary valuations at each prime. At m=4 and order 8 the combined 2-primary length stabilizes at 75 at depth 5, larger than either individual loss. The same lattice measurement underlies the motive comparison on multiplicity spaces.

- **Theorem 4 (four point feasibility).** At (a,d,n) = (7,30,75) there is an exchangeable switching law on sets of at most four labels whose averaged degree-two primitive products are positive definite and whose anchored harmonic tests pass in every degree. A diagonal-subset congruence obstruction with margin 630 excludes the proposed Seidel spectrum, not all spectra; the broader bound 74 is in merged #527 and open #531. Novelty of the averaged feasibility relative to the published de Laat et al. 4-point bounds remains unassessed.

- **Theorem 5 (squared Glennie invariant).** The 84-entry multiplication table of the compact real Albert algebra determines Q_8^2 on every real triple, with closed determinants -512 h^3 and -8192 h^3. The sign is not determined: identical tables give Q_8 = +4 and Q_8 = -4 on the collision family.

- **Theorem 6 (sharp ray bound).** On the integer coordinate lattice with cubic 6N and Chern functional 12 tr, at most 51 primitive positive rank one rays satisfy the fibre test. Their hull has dimension 27 and exactly 196608 facets, all permitting the local numerical type I update. This arithmetic is valid for any integral wall form and is not geometric evidence. The geometric fibre gate is conditional on open #531 and its cited semiampleness input; the three axis rays require r=2, with no fibration exhibited. Over the Coxeter maximal order the same gate gives 723 rays.

## Reproduce

```bash
cd studies/grothendieck-bridge-exceptional-jordan
CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check --jobs 2
sha256sum -c SHA256SUMS.txt
```

`run_r4.py` runs the verifier and the mutation harness under three interpreter modes. It requires exit code 0, zero bytes of stderr, and byte-identical output across the modes. The certificate file `grothendieck_bridge_certificates.json` is immutable; its SHA-256 is `e948cdc87ccf3553f9b14e8d87b7d9e7e5082b19752498ef4163ed5115d8d909`.

The manuscript pins the external companion inputs and their status. Neither the cited external framework nor its instances are verified here. The general arguments are written proofs under their stated hypotheses, not formal proofs; the finite checks cannot certify geometric realizability or priority.
