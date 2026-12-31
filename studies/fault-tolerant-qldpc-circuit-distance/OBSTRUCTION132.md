# OBSTRUCTION | No distance fourteen at depth five for the 132-qubit candidate

**Theorem.** For the supplied `[[132,2,14]]` matrices, every commutation-safe five-tick CNOT schedule with one ancilla per supplied row and exactly one gate per incidence has $\min(d_{\rm circ}^X,d_{\rm circ}^Z)\le13$ in the single-cycle experiment. This covers arbitrary gate orders, including ones that break all translation symmetries. The argument leaves open whether thirteen is attainable, and imposes no bound on six-tick schedules beyond the code distance.

## Moving several single-site faults

Use the [two-site hook argument](OBSTRUCTION.md) with a row of length five and a logical $F$ of weight fourteen. The hook after gate two represents the first two sites modulo the full stabilizer. A hook after gate three realizes the last two sites. Twelve single-site faults complete the logical. For a prefix these faults start at the initial data idles. For a suffix they start at the final data idles. The final syndrome is zero. Keep the notation $a$ for the outer site, $b$ for its neighbor and $j$ for the unique opposite check that must use $b$ at the boundary tick to avoid an immediate thirteen-fault witness. The only nonzero readout is then $j$.

Both necessary conditions and both inner-tick consequences from the [first proof](OBSTRUCTION.md) apply. The following additional condition suffices to exclude the remaining schedules.

* Pick $q$ in the intersection of $F$ and $j$, excluding $a,b$. Among opposite checks incident on $q$, choose a nonempty subset $S$ excluding $j$. Put $J=S\cup\{j\}$.
* For the prefix case, suppose all interactions on $q$ with $J$ come before all its remaining opposite-type interactions. Delay the single fault on $q$ to immediately after its last interaction with $J$. This toggles exactly the readouts in $J$, leaving discrepancy set $S$.
* For each $r\in S$, suppose a distinct site $w_r\in(F\cap r)\setminus\{a,b,q\}$ has $r$ as its first opposite-type interaction. Delay each of these faults until immediately after that interaction. Each move toggles only $r$, so all detectors vanish.
* For a suffix reverse all order comparisons and move faults from the end to just before the selected interactions. Products of faults at the same location cost at most one fault. Neither direction increases the fault count.

The simultaneous timing conditions would therefore produce a logical in at most thirteen faults. The checker forbids each such conjunction with a clause. The chosen sites and all partners in an exclusion belong to **the same** exhibited logical. No inference about unseen weight-fourteen logicals is needed.

## Certificate

The [checker](check_132_obstruction.py) tests [1,144 logicals per sector](results/obstruction/logicals132.json), builds all scheduling and exclusion clauses and checks the [empty-clause derivation](results/obstruction/depth5.lrat) by reverse unit propagation. There are 4,620 Boolean variables, 183,920 clauses and 784 derivation steps. Clause ordering and proof semantics agree with the [depth-six proof](OBSTRUCTION.md).
