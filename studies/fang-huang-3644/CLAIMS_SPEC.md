# Statement and verification contract

## Original quantifiers

[Fang-Huang v1, §7, printed p. 21](https://arxiv.org/abs/2611.27793v1) asks the following, with typesetting normalized.

> **Question 7.1.** For a connected graph \(H\), is it true that the maximum density of an \(H\)-intersecting family of graphs on vertex set \([n]\) for every \(n\ge |V(H)|\) is precisely \(2^{-e(H)}\), if and only if \(H\) is vertex-transitive?

All graphs are finite, simple and undirected. Host vertices are labeled. For \(h=|V(H)|, k=e(H)\), define \(D_n(H)\) as the maximum of \(|\mathcal F|2^{-\binom n2}\) over families with an injective edge-preserving map of \(H\) into \(G\cap G'\) for **each ordered pair**, including equal members. The map can depend on the pair. Extra edges are allowed. Define \(P(H)\) by \(\forall n\ge h,\ D_n(H)=2^{-k}\).

The question is \(\forall H\) connected, \(P(H)\iff\operatorname{Aut}(H)\) acts transitively on vertices. The fixed-copy lower bound and monotonicity imply equivalence of this all-orders equality with equality eventually, or equality of the limiting optimum. An isolated vertex can always be supplied at \(n\ge h\). With no edges the density is one. Adding isolates to a clique supplies disconnected examples only.

## Claims and scope

| ID | Claim | Evidence |
|---|---|---|
| A | For every \(m\ge7\) the complement of the \(m\)-prism is connected, transitive, and violates equality for **all** \(n\ge 2m\). | N0, [public issue](https://github.com/1337isnot1337/solved-conjectures/issues/3644). Independent hand proof. Both programs certify the base pair count, embeddings, group, edge count and strict inequality. |
| B | Complement of the square of a cycle works at every order \(s\ge32\) and every host \(n\ge s\). The least possible even and odd orders for this **full matching omission method** on connected transitive targets are 14 and 33. Bounded-degree transitive examples exist with an exponentially growing ratio. | Hand proof, finite counts and segment checks. No unrestricted minimality claim. |
| C | For a tree complement, an odd-unicyclic complement, or a cycle complement, the optimum at \(n=h\) equals \(2^{-k}\). Here “tree complement” means \(\overline H\) is a tree, and similarly for the other two conditions. | Parity proof for this particular order. |
| D | Every nonempty regular target of degree at least two obeys the canonical upper bound for any junta on at most \(k+4\) edge coordinates. | Hand reduction to 41 finite degree cases. Both programs exhaust these cases. |
| E | For two interchangeable anchors, adding \(t\ge1\) common degree-two neighbors and one leaf at one anchor gives a strict improvement for every host at least two vertices larger than the target. Three or fewer minimal generators cannot improve any target. | Counting proofs. Includes the three-edge path and paw. |
| F | The empty Fourier coefficient normalization and support constraint of the direct agreement-matrix bound cannot work even with a one-sided eigenvalue constraint for \(H=K_t-e,\ t\ge4,\ n\ge t+2\). More generally see the edge-transitive deletion lemma. | Character and propagation proofs. Local transform, cancellation and the six-vertex contradiction checked twice. No assertion about the actual optimum from this obstruction. |
| G | For \(1\le k\le6\), no isolates, at most eight nonisolated host vertices and at most \(k+4\) coordinates, exactly 31 of 99 eligible target types admit a strict improvement. Fourteen further target types of orders 9-12 have explicit improvements on larger hosts. | Two complete bounded decisions and separate witness tests. No upper bound on unrestricted densities from negative search rows. |

For cited clique results and historical conventions, see [the source record](PRIOR_ART.md). In particular the large-clique theorem has an absolute lower threshold on \(t\), followed by every \(n\ge t\).

## Machine inputs

* [survey.json](survey.json) contains a catalogue of 1,500 isolate-free unlabeled host representatives with one through ten edges and order at most eight. Digits come in successive endpoint pairs, zero-based, in lexicographic order. The `targets` values count eligible hosts for excesses 2, 3 and 4, respectively. In `hits`, each target maps to its host and a list of omitted-edge integers.

  Bit zero is the first host edge. All coordinates outside the host are free. A witness contains precisely the listed host patterns.

* [witnesses.json](witnesses.json) gives the base, square and small graph data. Group entries give order and the transitivity indicator. The extra seven-vertex witness uses the same mask convention. Each `long` entry holds target edges, host edges and group data. Keep all but at most one of the last four host edges with the earlier edges fixed.

  Labels use E for an edge, A for a two-edge path, B for a three-edge path, C for a three-edge star, D for a four-edge path, F for a four-edge star, G for the other four-edge tree, T for a triangle. Concatenation denotes disjoint union.

* The `degree_cases` keys are the digits \(d,r,p\) from the regular-target proof. For \(p=0\) set the unused \(r\) digit to zero. The lists give sorted numbers of distinct feasible full deletion masks in the nonempty cases. The `diamond_test` vector records the forced zeros, final displacement weight and number of nonzero local spectral entries.

* The panel compares the measure to \(p^{e(H)}\) at \(p=1/4,1/2,3/4\) in that order. Columns use \(j=1,2,3\) for the disjoint-copy thresholds in the report. The `controls` list counts graphs at the four \(K_4\) thresholds starting at three edges. Strings encode reduced rational numbers.

## Reproduction

Run from this directory with Python 3.14 as used here. Only the standard library is needed. The optional discovery pass writes JSON to stdout.

```sh
python -I -B explore_fh3644.py | cmp survey.json -
python -I -B verify_fh3644.py
python -I -B independent_recheck.py
python -I -B mutate_fh3644.py
python -I -B run_r4.py
sha256sum -c SHA256SUMS.txt
```

The R4 runner compares modes **within each program** and records the interpreter version. Re-running on another version may change the manifest entry for R4.json. The two independent audits read the same data and neither imports the search or the other audit. The mutation suite exercises the finite-input checks through the batch interfaces. Each original control must pass. Mutants must give explicit rejections.

An exception escaping the validator, a process error, stderr or missing output fails the harness. It does not measure coverage of arbitrary source edits or mutations of the prose. The full invocations additionally rerun the census.
