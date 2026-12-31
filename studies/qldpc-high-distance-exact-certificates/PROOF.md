# Why the CSS distance bounds are exact

## Algebra and upper bounds

For X logicals write H for the Z checks and S for the span of the X checks. For Z logicals exchange X and Z. All vector operations are over the binary field. The C program XORs columns to test every cross-check inner product. Commutation implies S is contained in the kernel of H. Elimination uses least pivots. For each free coordinate of H set it to one, set the other free coordinates to zero and back-substitute pivot bits. Projection to the free coordinates shows that these vectors form a kernel basis. Adjoining them to a basis for S must increase its rank by exactly

$$k=n-\operatorname{rank}_2 H_X-\operatorname{rank}_2 H_Z.$$

The C program checks both quotient dimensions and requires positive k. It takes w as the largest supplied row weight and q as the largest column weight in the vertically stacked checks, including redundant rows. A witness of size D proves an upper bound D when it has zero syndrome and nonzero remainder on reduction by S.

## Why an exhaustive search can stop at zero syndrome

If a logical of weight at most t exists, take a shortest one L. No nonempty proper subset P of its support has zero syndrome. Otherwise P is a shorter logical or P belongs to S and deleting it gives a shorter vector in the same nontrivial coset as L. Both contradict minimality. This permits pruning supersets of any nonempty zero-syndrome prefix, even if that prefix is a stabilizer.

## C branch and bound

For each cap t root the search at each possible least qubit of L, excluding all earlier qubits. A state stores a nonempty prefix, its syndrome, banned sites including the selected sites, and a remaining budget. At any proper prefix consistent with L some check is odd. The unused part of L must hit every odd check an odd number of times.

1. An odd check with no available site is impossible. If the count of odd checks exceeds the budget times the maximum column weight of H, the extension cannot reach them all. A greedily found set of pairwise disjoint available supports of odd checks also gives a lower bound on the number of additional sites. Prune when this bound exceeds the budget.
2. Choose an odd check with fewest available sites. Branch over those sites in increasing order. In each branch choose the site and exclude all earlier siblings. The least available site of L in that row gives a consistent branch. If only one site remains its column must clear the syndrome.
3. Each branch spends one unit. Nonzero syndrome at zero budget fails. At zero syndrome test membership in S and return a witness only for a nonmember.

Induction preserves a path to a shortest logical whenever one exists under the cap. Hence a completed unsuccessful cap excludes **all** logicals up to that weight. The default C run increases caps from one to the first hit separately in both sectors and checks the weight at the hit. It uses every physical site with no symmetry assumption, sampling, numerical tolerance or timeout.

## Independent Python check

The standard-library implementation uses Python integers, greatest pivots, descending roots and a syndrome table. It checks the supplied upper witnesses and solves the lower-bound problem directly at t = D − 1. Let r be the smaller of floor(t/2) and either three (D at least ten) or two. Tabulate all tails of weight at most r including zero. Each collision of syndromes gives a kernel difference of weight at most 2r ≤ t. Reject if that difference lies outside S. Consequently each representative differs from any discarded tail of that syndrome by a stabilizer.

Apply the shortest-support argument with the largest site first. At remaining budget r, the suffix of any counterexample is in the table up to a stabilizer. XOR the prefix with the stored representative of its syndrome. The result has weight at most t even if the prefix and representative overlap. A representative containing a previously excluded site is safe because the XOR still gives a valid kernel vector within the budget. Replacing a suffix by its representative preserves the logical coset. The table step can neither lose a counterexample nor create a false one.

A commuting CSS Pauli has both components in their respective kernels. If it is nontrivial, at least one component is nontrivial in its quotient. The weight of their union is at least that component's weight. A pure-sector witness attains the smaller minimum, proving the stated code distance.

## Replay and scope

Each candidate's `exact.json` records the witnesses, ranks, CPU times, C source digest, ordered check digest, cap results and node counts. The challenge certificate uses its canonical digest with sorted rows. Its ladder lists every unsuccessful cap. These are solver-level certificates. Counts alone cannot establish completeness. Check the submitted matrices independently with `python3 -I -B verify_css_qldpc_exact.py --standalone`. The verifier needs no C executable, parent code, auxiliary certificate or network.

The C input starts with n, number of X rows and number of Z rows. Each X row, then each Z row, gives its size followed by distinct zero-based indices. Each header value is at most 192 and rows are nonempty. Small-case brute-force tests compare both the C and Python implementations against literal enumeration on small binary spaces. See [results/r4/](results/r4/) for independent runs and adversarial checks.
