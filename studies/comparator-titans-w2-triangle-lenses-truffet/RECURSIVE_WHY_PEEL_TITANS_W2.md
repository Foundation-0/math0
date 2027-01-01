# Operational T1-T4 false-bedrock sieve

Run each `verify_*.py` program with `python3 -I -B` from the package directory. Every `need` guard raises an explicit failure. A negative test succeeds only when the same certificate checker rejects the changed data with the expected reason. An unrelated exception, a different reason or survival of the mutation stops the run.

Each stage below gives the claim to challenge, the test and the point where the argument can safely stop.

## T1. Are these the right problems?

1. Check three distinct stems against all 40 distinct excluded stems. Substitute an excluded stem and require `selection`.

2. With `refs` present, verify the full source digests, inclusive line ranges and declaration names. The proof document, when present, must contain each verbatim block. A missing file in a present checkout or a changed byte fails the check. Without `refs`, skip just the upstream comparison.

3. Check binders against the declarations in the appendix. Preserve the matching hypothesis in the exact signature, the separate full dual and subtype, all ordered cross-row tests, and both real normalizations. A shared namespace is insufficient evidence of a file collision. Check the actual file and its imports.

Stop at the pinned source definitions. The labels of the research topics alone establish none of these propositions.

## T2. Which local mechanisms actually force the conclusion?

| Claim under test | Positive computation | Matched challenge and expected rejection |
|---|---|---|
| Each tip has its own old edge | Enumerate all six label orders in three graphs | Duplicate one label, `labels` |
| The new edge is opposite the chosen tip | Compare lifted vectors with enumerated tight indicators | Rotate the copied coordinates alone, `opposite` |
| The correct slice has mass one | Count all cut sizes from endpoints | Select mass three, `slice` |
| Opposite gate products consume slack | Enumerate pairs of disjoint families on chains and a branching tree | Multiply the required payment by $6/5$ on $(10,-1,0)$, `crossing` |
| Each atom has disjoint paths | Track all occupied vertices | Reuse vertex one, `disjoint` |
| Every atom satisfies its energy cap | Sum squares before averaging | Replace radius five by four, `radius` |
| Domination constrains eligibility | Recompute lower and upper pairs before every advance | Pick $(0,0)$ first, `forced` |
| Erased columns remain null | Inspect both rows and the cost in each state | Reinsert zero into the erased cost column, `well formed` |
| Substitution updates cost too | Rebuild every coefficient and clean each row | Change the final cost to zero, `transition` |

The crossing mutation has an explicit obstruction. The full path has sum nine and slack twenty. The opposing family uses the first singleton and the last two vertices, with slack zero and gate sum minus one. The true payment is eighteen, and $6\cdot18>5\cdot20$.

## T3. Do local witnesses survive averaging and quantifiers?

* For the triangle, recover simplex coordinates on vertices and check all nonempty old supports. The half mixture with the loose vertex has mass two and fails reconstruction. To pass from this finite check to arbitrary polytopes use the linear cut identity, strict-segment test and two inverse face maps in Section 1. No simplex assumption enters that proof.

* For the lens, enumerate all ternary tests and ancestral heads for parent arrays $(-1,0,1)$, $(-1,0,1,1)$, $(-1,0,0,1,2)$ and $(-1,-1,0,1)$. Check the sum of both restricted squared norms and the squared prefix extrema against disjoint packings. In the pooled law flip one sign (`pool`) and separately shorten the second atom's last path to vertex one (`mean`).

  This second mutation leaves its energy unchanged. Recompute expected energy, slack, error, mean gate coefficients and the centered pairing on the original law. Independence is used for two copies in the crossing estimate, never between an atom and its own sign. The universal step uses finite convex separation, then a fresh ancestral hull for each test.

  No dual norm approximation is assumed.

* For the tropical system, evaluate both ordered cross-row inequalities for variable real shifts by the symbolic witness in Section 3. Check six shifts per parameter pair computationally. A fixed zero witness fails at minus ten (`cross rows`). The candidate $(0,0,0)$ fails `feasible`. Taking the output itself instead passes feasibility but fails `gap`.

  The region identity in Section 3 proves optimality for all normalized real inputs. The 147 rational probes only exercise that identity.

## T4. Can a stronger assertion or a different runtime break it?

* In the lens comparison, the matrix for four times the quadratic form is $\left(\begin{smallmatrix}13&1\\1&5\end{smallmatrix}\right)$. Verify its trace, determinant and discriminant. Test $10/3$ by principal minors and reject $13/4$ by the negative determinant (`cone matrix`). This mutation concerns the scalar comparison alone.

  For a genuine lens obstruction, reject the squared multiplier $199/100$ at $s=1/32$ (`squared constant`). The limiting example proves sharpness of the exponent. A tight scalar inequality alone cannot establish the best lens constant.

* Run each verifier with `-I -B`, `-I -O -B` and `-I -B -W error`. Require exit zero, identical stdout across modes per verifier, empty stderr and no bytecode caches. Repeat in an otherwise empty directory containing only the verifier. The mathematical checks must still execute. A provenance skip is acceptable only in the detached runs.

* Verify the seven-file manifest with `sha256sum -c SHA256SUMS.txt`. Rerun these stages after any change. Mathematical checks, local Lean elaboration and artifact integrity are separate evidence. Any failed stage reopens its own claim.
