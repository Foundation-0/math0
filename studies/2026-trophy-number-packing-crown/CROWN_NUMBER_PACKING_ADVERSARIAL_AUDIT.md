# Adversarial audit of the totient and local ring results

## Verdict

Both public assertions pass the mathematical review and direct elaboration from standard input with formal toolchain 4.34.1. Both standalone verifiers pass all three modes. The totient assertion is conditional. The second assertion requires an example of a ring and says nothing about the geometry of a particular surface. Neither conclusion depends on the finite computations.

## Scope and provenance

The audit consulted just the two public statement files in the public statement set for upstream content. It used no git objects, upstream proofs or manuscripts. The proof review concerns the new local files. This records the auditor's own access and the inputs examined. File comparisons cannot establish the history of another person's reading.

The exclusion lists in the board instructions and the local brief give the same 52 distinct stems. The two locked stems are distinct. Exact intersection is empty, and no excluded stem occurs even as a substring of either name. Sorting the exclusion set case sensitively, joining with a single LF and omitting a trailing LF gives SHA-256 `8bcff2bc18faac50908fbc23324654ee7e12792ad86e9618d71db01acb2b0be9`.

| Public file and lines | Checked declaration | Corresponding proof lines |
| --- | --- | --- |
| `TotientCompanionZero.lean` 95 to 98 | `OAI.TotientAsymptotic.companion_zero_case` | `TotientCompanionZeroProof.lean` 137 to 140 |
| `SurfaceConeCandidateSupport.lean` 8 to 13 | `OAI.SmallCM.candidate_ring_properties` | `SurfaceConeCandidateSupportProof.lean` 281 to 286 |

The declaration bytes through the opening proof marker occur exactly once in each corresponding source. The totient context and definitions on public lines 7 to 91 also match byte for byte. The namespaces and elaborated types agree.

In particular the first declaration retains the positive natural parameter hypothesis, strict seed inequality, positive real test point and half-open parameter interval. The second quantifies over a small type, then a commutative ring, domain, Noetherianity, integral closure, locality and a complex algebra, in that order.

It uses the maximal ideal of that ring, dimension exactly three and the induced scalar map to its residue field.

## Totient argument

1. The least preimage is positive for an attained value, which itself is positive. Negating the seed condition gives \(\ell(d)\le kd\) for every attained value. The default value zero extends the bound to all natural indices. The formal case split and cast preserve the direction of the inequality.

2. With \(x\ge0\), membership of the integer interval gives \(d\le\lfloor x\rfloor_+\le x\). Thus \(\ell(d)\le kd\le kx\) contradicts the strict lower test. This empties the filter even at zero. No upper-window assumption is needed for this implication.

3. Conversely a seed is counted at \(x_0=\max(d,\ell(d)/(k+1))\). The inclusive bound holds there and both candidates for \(kx_0\) are strictly below \(\ell(d)\). For \(k>0\) the excluded right endpoint is \(\ell(d)/k\). For \(k=0\) there is no finite right endpoint. This converse in the written proof concerns the count alone.

4. At \(d=0\) the real quotient is zero. At ratio zero both clips are zero by total division. At \(0<r\le k\) division by positive \(r\) makes both clips one, including equality. Above \(k\) their difference is \(\min(r-k,1)/r\). Thus each guarded outer term under the hypothesis is individually zero, irrespective of the inner real value.

5. The finite-support sum of that zero function vanishes at every height, including height zero. There is no rearrangement of sums or need to assume convergence of a tail expression. The constant sequence tends to zero along the nontrivial filter at infinity. The formal proof uses this limit and restricts its stronger universal result to the public domain.

The test \(k=1,d=2,x=2\) gives least preimage three and weight \(1/3\). It detects dropping the hypothesis. At \(k=x=1\) a weak lower inequality would admit \(d=1\) incorrectly.

## Series argument in the written solution

* Each coefficient of a product is a finite convolution. The largest lexicographic terms of the lowest homogeneous parts give a unique nonzero leading product. This proves additivity of order and rules out zero divisors.

* Nonzero constant term gives geometric inversion, coefficient by coefficient. The kernel of the constant map is the ideal of the variables. Grouping monomials by a chosen divisor of degree \(r\) gives a finite expression in its \(r\)-th power. Compatible truncations therefore determine exactly one series. Constants split the residue map.

* A nonzero lowest form has a nonvanishing direction over the infinite field. An invertible linear substitution and multiplication by a unit give \(F=T^d+h\) with the coefficients of \(h\) in the smaller maximal ideal. The shift deleting \(d\) terms preserves coefficient precision. Multiplication by \(h\) gains one power of that ideal.

  Completeness and separation of the smaller ring give existence and uniqueness of the quotient by iteration.

* Dividing \(T^d\) gives quotient one modulo the smaller ideal, hence a unit. The resulting monic polynomial has reduction \(T^d\). Ordinary monic division and uniqueness of the series remainder identify the quotient with a free module on the first \(d\) powers. A submodule is finitely generated by induction on this rank using projection. Lifting generators and adjoining the original divisor proves Noetherianity.

* In the factoriality induction the product of primitive polynomials stays primitive by reduction modulo any prime. Coprimality clears the scalar denominator, and monicity makes the remaining leading factors units. Positive degree monic factors would reduce to positive powers of \(T\) and both would be nonunits as series. This contradicts irreducibility.

  The polynomial quotient embeds into the corresponding field quotient by unique remainders, proving primality. Additive order terminates factorisation. Clearing a monic equation for a reduced fraction then forces its denominator to be a unit.

* The coordinate quotients are domains and the next variable survives, giving the lower bound. Above the first nonzero prime use the finite free quotient. Comparable distinct primes cannot contract equally. After quotienting by the smaller prime and inverting the nonzero base elements the larger prime would survive as a nonzero proper ideal in a finite-dimensional domain over a field.

  Such a domain is a field by injectivity and surjectivity of multiplication by each nonzero element. The first inclusion from zero costs one step, and induction bounds the remaining length. The base field has dimension zero.

These checks cover the two arguments and the 27 reductions in the accompanying explanation.

## Independent review of the formal ring proof

The formal witness is the iterated one-variable series ring over the complex numbers. The proof uses a different route to integral closure and dimension from the written argument.

* `strip_initial` inducts on an index with nonzero coefficient. Each division by the variable lowers this index. `remove_shift` recovers coefficients in the base ring by reading the shifted indices. This operation needs no invertibility of the variable.

* `ps_normal` embeds the fraction field into that of the series ring over the coefficient field. Injectivity follows from the coefficient embedding and the fraction field maps. Integrality supplies one nonzero denominator clearing every power. It remains nonzero after mapping.

  Almost integrality over the Noetherian series ring over a field gives integrality there, so integral closure of that ring supplies a series representative.

* `descend_const` removes the initial power of the variable from the denominator using the shift lemma. The remaining nonzero constant clears all powers of the constant coefficient. Noetherianity and integral closure in the base ring then put that coefficient in the base. In `descend_coeff` the mixed-power induction keeps the same denominator after subtracting this constant.

  Dividing the difference by the variable shifts its \(n\)-th power by exactly \(n\) places. This gives the induction hypothesis for the next coefficient. Choosing the coefficients, applying extensionality and using the injective lift recover the original fraction.

* `ps_dim` uses the variable as a nonzero divisor in the maximal ideal. Its principal ideal is the kernel of the surjective constant map, so the quotient is the coefficient ring. The local Noetherian dimension formula applies at each of the three steps. The field starts at dimension zero.

* `ps_three_residue` uses injectivity from the field and lifts any residue representative. Successive constant terms give a scalar whose difference from that representative is a nonunit. In the local ring this means exactly that the difference has zero residue.

* `tripleComplete` transports completeness from the finite multivariate series ring. The two successive variable splittings send the three generators to the outer variable and the two nested constant images of the inner variables. Each is a nonunit. Conversely, `reducePower` removes a variable multiple from a nonunit and passes to its nonunit constant coefficient.

  Three reductions end at a nonunit of the field, necessarily zero. This proves equality of the transported ideal with the maximal ideal in both directions. Completeness is therefore for the required ideal.

Each source imports only the installed mathematics library. Direct elaboration from standard input with formal toolchain 4.34.1 used the prebuilt library, one complete source at a time, with a type query and an axiom query for the public theorem. Both exited successfully. Both axiom lists consist exactly of `propext`, `Classical.choice` and `Quot.sound`.

The files retain `uncompiled_source` for the separate project build, which was not run.

## Independent finite tests

The independent implementation uses only the standard library. It was written before inspecting the other verifier's code. The scripts have no shared nonblank source lines. The two test designs use different representations.

* Subtracting proper divisor contributions in increasing order inverts \(\sum_{d\mid n}\varphi(d)=n\), obtained by grouping residues by their greatest common divisor with \(n\). The search through \(8192\) is complete for values at most 64. Indeed each prime power \(p^a\) contributes \(p^{a-2}(p-1)^2\) to \(\varphi(n)^2/n\) by the prime factor formula.

  Only \(2^1\) contributes less than one, giving the lower bound \(1/2\). The empty product covers one.

* The search finds 27 values. There are 30,072 ratio tests and 1,549 count probes at cut points and between them, including 154 nonempty counts. The six zero cases refer only to the bounded table. A separate prime sieve and changes in interval counts check the 80 first occurrences through argument 256, both sample maxima and all 6,150 quarter points including \(k=0\).

* Base 13 encodes triples through degree six without carries in a pairwise product. Exact Gaussian rational arithmetic checks 84 monomials, seven ideal powers, 35 unit projections and 420 products of homogeneous forms. The latter fit within the truncation. A truncated ring itself can have zero divisors.

* The 120 multinomial inverse coefficients through degree seven satisfy the coefficient recurrence. For the prepared quadratic, the three shifted multipliers change the last exponent by \(-2,-1,1\). Enumerating words whose partial sums stay nonnegative counts precisely the surviving terms. Each letter costs one degree in the first two variables.

  Multiplication by the original divisor leaves just the monic term above degree one in the last variable at all eight precisions.

* The independent verifier rejects eight deliberate errors covering zero division, a seed weight, both count outcomes, a missing generator, a corrupted inverse, an incompatible projection and a false residue. The primary verifier rejects its six mutations. Neither set of finite tests establishes a universal theorem.

## Reproduction and checksums

Each run used interpreter 3.14.8 in a fresh directory containing only the script under test. The options were `-I -B`, `-I -O -B` and `-I -B -W error`. All six processes returned zero, wrote 0 B to stderr and left no additional file or directory. Thus `PYCACHE=0`. Within each row the three stdout byte strings were equal before hashing.

| Script | Stdout bytes | Stdout SHA-256 |
| --- | ---: | --- |
| `verify_crown_number_packing.py` | 177 | `3ef57954a0532711a84217239e7474846b7fb951d8872c7762c32b41168fa2cf` |
| `verify_crown_number_packing_independent.py` | 369 | `1f8fb0a1550feebb04da546dd9860d1f01e5faa29f3bffba6d0ddc9da1ee551d` |
