# Independent adversarial audit

## Scope and method

The six supplied JSON contracts name eight declarations. Each corresponding Lean block in the proof matches the indicated source lines verbatim, through `:= by`. The Lean blueprints have status `uncompiled_source`. They have no kernel certification here.

| Source under `refs/ComparatorChallenges/` | Declarations | Test of the transfer to the statement |
|---|---|---|
| `SnakyCertificate.lean:1387-1393` | 1 | Actual concatenation, all indices, all four exclusions |
| `SnakyConditional.lean:44-53` | 1 | Empty start, diagonal openings, uniform policy, final guard |
| `SnakyTwentyOne.lean:45-54` | 1 | Separate 21-move certificate and the same policy argument |
| `ThreeStateTreeClauses.lean:92-93,96-97` | 2 | Unordered observations, strict threshold, positive limit |
| `ThreeStateSupercritical.lean:98-99,102-103` | 2 | Both extra hypotheses, changed convention on null observations |
| `HadamardCubeFiber.lean:28-32` | 1 | Column-to-row transfer, arbitrary complex labels, possibly empty fibre |

`verify_comparator_wave4_independent.py` reads the six Lean files, six JSON files and `snaky21.txt`. It pins all thirteen inputs, checks the metadata and reconstructs the finite data. It neither imports nor executes another verifier. The shared inputs and the agreed row serialization suffice to compare results. 

I checked the literal 21-move data against the upstream version identified in the proof by direct byte comparison. No downloaded solution code is needed. The two scripts share no implementation.

## 1. Snaky

### What the finite calculation proves

I decoded the 35-move entries as restricted literals and reduced the binary append expression in the source. The decoder uses the actual references within each chunk. It checks 610 nonempty lists with declared index equal to position plus six, and strict descent for every term. Thus neither the empty-entry default nor the nondecreasing-child fallback is invoked. 

The counts for arities 1 through 13 are
`1,338,96,92,44,19,9,4,2,2,0,2,1`. Multiplying by arity before summing gives 1,837 placements. The raw range test is stronger than interpreting out-of-range numerals modulo the size of a finite type.

For the 21-move dialect I reduced each line from right to left. A closing parenthesis separates an inline subtree. Its pivot finishes that subtree in the enclosing coordinate frame. Numbered references must already exist, even inside parentheses. The placement codes negate input coordinates before a possible swap. They correspond to Lean indices `0,1,4,5,2,3,6,7`. 

In this table the bases are unshifted and the digits denote coordinates directly.

For each fork I assigned one bit per child occurrence, with a bit set in a cell's mask precisely when that child contains the cell in its envelope. Every all-ones cell and every child prerequisite must be owned after the pivot. Removing the pivot gives the computed requirement. I separately recomputed the available children for each remaining internal cell and an exterior representative. 

The survivors form the nonempty complement of the mask. Older blockers are excluded because each child envelope lies in its parent. Extra Maker cells can only remove legal replies. This partition covers the infinite grid.

| Quantity | Lean table | 21-move literal |
|---|---:|---:|
| Numbered cards with bases | 616 | 728 |
| Inline combinations | 0 | 898 |
| Numbered references | 1,837 | 4,089 |
| All edges, including inline children | 1,837 | 4,987 |
| Fork reply classes before adding the 35 opening | 26,703 | 37,042 |
| Total numbered requirements | 2,869 | 3,256 |
| Total numbered envelope sizes | 29,578 | 20,921 |
| Total numbered heights | 6,438 | 5,050 |
| Maximum numbered height | 34 | 21 |

Both full numbered-row digests match. The serialization in Section 1.3 of the proof includes both coordinate sets, the index and height for every base and numbered row. Inline forks are individually checked before any enclosing card is formed.

The tables account for 63,745 local reply classes. Counting the two additional forks in the 35-move strategy adds 685 classes for the reversed card and 837 for the opening, for a total of 65,267. These counts include one exterior class per fork.

### Attacks on the openings

* Row 6 shifts by `(-4,-1)` in signed arithmetic. Dropping the singleton common envelope loses `(-4,-1)` itself and allows the only child to be blocked. Changing rotation 0 to 1 changes the requirement. A self-edge, empty list, skipped index and raw code 8 fail validation.
* The exclusions for rows 557, 595, 603, 615 have zero hits on the entire respective envelopes. 

Strengthen them to include, respectively, `(-2,-2)` or `(-3,-1)`, `(-2,-1)`, `(-2,0)`, and `(0,-1)`. Each added cell belongs to the envelope. Each original row has its exact stated singleton, size and height.
* Sending only the single prerequisite to the first move leaves common envelope sizes 57, 25, 9, 5 as the four groups are added. The final five cells are the origin and its four diagonal neighbors. 

Recomputing 615 from its children with pivot `(1,0)` gives precisely the origin as prerequisite and unchanged height and envelope. Its eight orientations leave only the origin common to all 40 children. The added opening therefore starts empty at height 35.
* For card 727 the 32 children all require exactly `(8,8)`. After groups 648, 708, 712, 713, 725, 726 the common nonpivot counts are 35, 31, 21, 12, 4, 0. 

The result has height 21, no requirement and 251 envelope cells in the stated 17 by 17 square. Deleting `648:043` leaves `(5,11)` and `(6,10)`. Pivot `87` leaves `(8,8)`. Confusing the two codebooks leaves 8,274 prerequisites. The verifier rejects malformed references, rotation 8 and broken nesting.

### Quantifiers and exact horizons

The strategy may choose a new applicable placed card at each turn. For nonempty requirements, intersect all possible shifts sending each required point into the current Maker set. For an empty requirement, at most one nonnegative horizontal shift per envelope-point and blocker pair is forbidden. The fallback is the first unused point on that ray, also when the sets overlap or the remaining count is zero. 

If the pivot is already owned, the fallback costs a move and gives Breaker a real reply. The fork argument still applies because post-move ownership contains the pivot and every prerequisite. The cards are closed under the required placements since signed coordinate permutations compose. All 64 compositions were checked.

Thus before each move a completed target persists or an applicable card has height at most the remaining count. A fork needs at least two moves, so every reply used to select a surviving child is constrained. At one remaining move a needed card is a base. The choice rule precedes the quantifier over reply sequences. 

The proof separately counts fresh insertions through prefix length \(N-1\) and the last Maker insertion. I replayed deterministic nearby replies, the nonlocal 21-move example and a diagonal 35-move play. In each horizon the final reply can copy the last Maker cell. This refutes disjointness from \(B_N\) while preserving every requested conjunct, including disjointness from \(B_{N-1}\).

## 2. Reconstruction on trees

I used an independent scalar score \(f=(2,-1,-1)\) to check the constants. Write \(\mu=E K\), \(\nu=E[K(K-1)]\) and \(\rho=\mu\lambda^2>1\). Both channel definitions give \(Pf=\lambda f\). For the score sum \(X_n\) on the observed leaves, repeated multiset elements contribute with multiplicity. Conditional means are \((\mu\lambda)^n f_i\) at root spin \(i\), including the alternating sign when \(\lambda<0\). 

With uniform root, child subtrees have the same marginal law as a fresh tree. Ordered distinct-child pairs give

\[
 E X_{n+1}^2=\mu E X_n^2+2\nu\lambda^2(\mu\lambda)^{2n}.
\]

The factor 2 is the uniform mean of \(f^2\). Finite second moments follow by induction, since the offspring second moment is finite and the score sum squared is bounded by the offspring count times the sum of the children's score squares. For \(R_n=E X_n^2/[2(\mu\lambda)^{2n}]\), the recurrence is \(R_0=1\), \(R_{n+1}=R_n/\rho+\nu/\mu^2\). Hence \(R_n\le C=\max(1,\nu\rho/[\mu^2(\rho-1)])\).

At positive mass let \(p\) be the posterior, \(u\) the uniform vector and \(Z=3p_0-1\). Relabeling all spins permutes the observation space and the posterior coordinates while preserving the marginal. This gives \(E Z^2=3E\|p-u\|_2^2\). Pointwise \(\|p-u\|_2^2=p\cdot(p-u)\le\max_i(p_i-u_i)\le\mathrm{TV}(p,u)\). Since \(E[ZX_n]=2(\mu\lambda)^n\), Cauchy-Schwarz gives advantage at least \(2/(3C)\). 

Neither posterior convention affects the weighted sum at zero mass. The clauses yield zero there while the other definition gives the uniform vector.

A separate argument is needed for a limit. Replace each observed leaf independently by its depth-one bag and keep the nesting. Reordering siblings within each multiset leaves this transition law unchanged. Induction on observation depth gives a transition independent of the hidden root given the observation from depth \(n\) to \(n+1\), including empty subtrees. 

The signed joint-minus-product masses pass through this kernel. Their sum of absolute values contracts by the triangle inequality and unit row sums. All observations at any fixed depth form a countable type and the two underlying probability masses bound the absolute series. This gives a decreasing sequence with positive infimum. 

The strict inequality implies \(\mu>1\) since \(|\lambda|\le1\), supplying the extra hypotheses for both other declarations.

The independent calculation compares the entire recursively drawn law to the leaf-expanded law, retaining full nested bags. It checks conditional signs, unconditional second moments, posterior projection, multiplicities, extinction and monotonicity.

| Regular case | Exact advantage |
|---|---|
| \(b=2,\lambda=3/4\), depths 1, 2, 3 | \(13/24,\ 3025/6144,\ 14695696033/32614907904\) |
| \(b=4,\lambda=-1/2\), depth 1 | \(5/8\) |
| \(b=5,\lambda=-1/2\), depth 1 | \(31/48\) |
| \(b=1,2,\lambda=1\), depths 1, 2 | \(2/3\) |
| \(b=0,\lambda\in\{-1/2,0,1\}\) or \(b=2,\lambda=0\), depths 1, 2 | 0 |

For \(b=0\) the only observation at positive depth is the empty bag. The raw score and its second moment vanish, and the posterior is uniform. An earlier sign diagnostic divided by \(|(\mu\lambda)^n|\) at odd depth even when \(\mu=0\). The verifier now checks the raw moments in all cases and tests the effect of unsigned normalization only when the denominator is nonzero. 

The childless regression covers both channel endpoints and zero.

For the critical four-child example the recurrence gives \(R_6=11/2\) and grows linearly. The strict supercritical proof does not extend there. At \(b=1,\lambda=1\) reconstruction still holds, but \(\rho=1\) rules out substituting this case in the formula for \(C\). The noiseless equality case of the supercritical bound uses \(b\ge2\). 

For Poisson offspring the factorial shifts of the **entire** nonnegative series give \(\mu=d,\nu=d^2\). The finite coefficient and prefix checks exercise reindexing. A bounded test law with probabilities \(1/3,2/3\) at 0,3 shares these two moments at rate 2 and allows exhaustive depth-two PMFs. It serves only as a control. No finite truncation is used to deduce a Poisson limit.

## 3. Six-point design

The hypotheses give column identities. A scaled conjugate transpose is a left inverse, hence also a right inverse in finite equal dimensions. Apply this separately to both matrices. For distinct rows the unit ratios \(z_k\) satisfy \(\sum z_k=\sum \bar z_k^2=0\). Consequently

\[
 0=\sum (z_k^3-b)\bar z_k^2=(a-b)\sum_{z_k^3=a}\bar z_k^2.
\]

Cancel only \(a-b\) and multiply the fibre equation by \(a\). This gives the requested sum since \(z^3\bar z^2=z\) on the unit circle. This also works for empty fibres and for an unused zero label.

The integer check sums in the basis \(1,\omega\) with \(\omega^2+\omega+1=0\). It counts all 462 unordered size-six bags of sixth roots. Exactly three satisfy both moments, one with both cube values. Multinomial weights recover 46,656 ordered words, 900 passing and 720 mixed. The mixed scalar bag alone says nothing about extension to a matrix. The displayed ternary design in the proof supplies the matrix witness. 

Equal rows give sum 6. Fourier rows 0 and 3 give sum 3 on the positive fibre when the square Gram condition is dropped. Flipping entry \((0,0)\) of the ternary design preserves the square Gram but leaves a negative fibre of sum \(-1\) for rows 0 and 1. These controls isolate the distinct-row hypothesis and each of the two matrix hypotheses. The proof does not need both labels to occur or to be nonzero.

## 4. Reproducibility

I executed each script with `python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error`. For each script I compared stdout byte for byte across its three runs. All six exit codes were zero, each stderr was 0 B and each cache scan gave `PYCACHE=0`. Source inspection and syntax-tree checks found standard-library imports only, no bare assertions and no floating-point or complex literals. 

The scripts emit different diagnostic detail and agree on both table digests and the shared exact results.

| Script | stdout bytes per mode | SHA-256 of stdout |
|---|---:|---|
| `verify_comparator_wave4.py` | 1,083 | `973ce25efcf6e8ebd940884db401379682e184002cafac7f6eed0e4e6bb42fed` |
| `verify_comparator_wave4_independent.py` | 1,083 | `23f9387535715b0e2a92341bc5484afba025cb1274c828c6019d982c54485d2b` |

## 5. False-bedrock sieve

I reviewed all six groups in `RECURSIVE_WHY_PEEL_COMPARATOR_WAVE4.md` against the statements and the independent checks. Each group addresses T1 through T4.

| Group | T1 falsifier | T2 implication | T3 cross-check | T4 scope |
|---|---|---|---|---|
| Stored rows | A self-edge changes recursion | Ordered chunk expansion and strong induction | All terms and row totals | Exactly indices 0 through 615 |
| Fork and strategy | A common free cell kills every child | Guarantee ownership and rescan by state | All reply classes, pivot reversal, final collision | One policy before all legal sequences |
| Shorter game | The direct 19-high anchor leaves 56 possible replies | Use the distinct empty-root certificate | Reverse parser, deletion and codebook mutations | No optimality or finite-board inference |
| Monotonicity | One ordering undercounts mixed children | Leaf expansion is a kernel on multisets | Full PMF equality under two constructions | Countable sums, both null conventions |
| Positivity | Unsigned normalization reverses an odd-level mean | Signed correlation and bounded second moment | Scalar moments and shifted coefficients | Strict threshold, no necessity claim |
| Cube fibre | Three separate hypothesis failures | Both row identities isolate the selected fibre | Matrix and weighted scalar enumeration | General complex proof covers empty fibres |

The additional symmetric-polynomial observation is consistent. The first two coefficients vanish by the two moments. Complementary subsets multiply their conjugates by the product of all six units, forcing the fourth and fifth coefficients to vanish too. The resulting polynomial is quadratic in the cube. None of the proofs requires a classification of full matrices.

The evidence supports the eight mathematical declarations. `NO_FORCED_LINK` applies to formal acceptance, optimal move counts, additional board restrictions, a general critical reconstruction criterion and any proposed matrix classification. Validate the frozen package with `sha256sum -c SHA256SUMS.txt` from this directory. The manifest includes the audit, so the post-freeze check is reported separately.
