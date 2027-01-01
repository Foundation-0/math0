# Recursive proof audit for three openai/math declarations

Treat a claim that looks immediate as an obligation. Write down its quantifiers, the object that certifies it, the operation that produces that object and the first input on which a tempting shortcut fails. Reapply the four tests below to each unresolved premise. Reject a circular dependency.

For a recurrence record the decreasing quantity and verify its terminal case before returning to the parent claim.

## T1. What exactly has to be proved?

Compare the declaration bytes, surrounding definitions, binder order and file scope against `lean/ComparatorChallenges/` at `a2bbc6fd79ca59f967fa6599169d1e688ca75185`.

In `verify_titans_w3.py`, `sources` checks the three distinct stems against all 43 exclusions, verifies the upstream file and line digests when available, and checks the manuscript declarations when present. Reject a duplicate, excluded stem or changed declaration.

In a detached run, record the missing input explicitly and continue through all mathematical tests.

| Declaration | Quantifiers and output that must survive |
|---|---|
| `EgyptianFractions.lean:64-68` | Every natural length, finiteness and count, then every expansion and every zero-based coordinate. Positivity starts at one.

|
| `SwitchChain.lean:163-164` | After the size, degree and graphicality hypotheses, take any two labelled states of that same degree function. Produce directed reachability, including a path of length zero. |
| `Nagata.lean:174-181` | For each nonzero finite cycle, use the four conditions only on its support.

Produce one nonzero homogeneous equation of positive total degree with exact ideal-valued multiplicities. |

## T2. Why would the shortcut fail?

Challenge the proposed inference with a small input. If it fails, strengthen the intermediate invariant without changing the target.

| Tempting inference | Adversarial input and decision |
|---|---|
| A natural cardinal bound implies finiteness. | An infinite set also has `Set.ncard` zero. Demand an injection into a finite type. Test the empty length and the tuple (1). |
| Any ordering of a unit sum works. | (6,2,3) has first denominator greater than three. (2,2) also sums to one.

Reject both by strict increase. |
| Full degrees suffice after freezing vertices. | For the two seven-vertex states in the paper, a full-degree tie offers only frozen vertex 6 on the first side. Reject that move and require a comparison inside the active set. |
| A matching replacement is automatically a step.

| A repeated vertex, a missing removed edge or an occupied added edge invalidates the proposal. A stationary invalid proposal gives no step. Check both directions explicitly. |
| A generator of a principal ideal is always homogeneous. | $(X+1)$ has a mixed-degree generator. Require membership of each homogeneous component in the ideal.

|
| The right degree proves the cycle equality. | Orders $(2,3,2)$ and $(3,2,2)$ both give degree nine. Divide out each prime and require precisely the recorded exponent and a final unit. |

## T3. Why does the construction terminate and preserve the invariant?

**Fractions.** Why can the positive remainder be bounded away from zero? A proper prefix has product $P$, and $P$ times its remainder is an integer because every prefix denominator divides $P$. A nonempty tail makes that integer at least one. Ordering now bounds the next denominator by the remaining length times $P$.

Each earlier coordinate has a smaller index, and the empty prefix has product one. Return from this induction with the coordinate bounds, then subtract one to construct the injection. For the stronger last-coordinate result, a first failed greedy prefix would force contradictory product inequalities. The full prefix is excluded since its remainder is zero.

**Graphs.** Why is a second endpoint available? Equal degrees minus equal frozen contributions leave equal active counts on the two sides. Delete the possible mutual neighbor from each of the two compared rows. Their size order survives, and the pivot lies in just the smaller or equal row, forcing an opposite witness. Why is the result still a state?

The disjoint replacement removes and adds one neighbor at every touched label. Freeze a row only when it agrees. With the pivot held fixed, the lexicographic pair of active size and pivot disagreement decreases, first by two in disagreement during a repair or by one in size at a freeze. Empty active set means equality.

A repair made at the destination must be inverted and appended. This closes the directed path.

**Cycles.** Why is a lower component impossible? The generator divides that component and nonzero products have additive total degree. For a nonzero component the two degree inequalities therefore coincide. Why can one read off the ideal weights? A nonzero generator of a proper prime ideal is prime.

Its class gives one singleton, powers multiply that weight, and the pushforward sends the class to its original ideal. Remove one support element and recurse. The empty product is one with zero cycle. Restore a generator power by multiplication of nonzero polynomials and addition of their factorizations.

Only at the outer nonzero cycle is positive degree required. A degree-zero nonzero polynomial would be a unit and have zero cycle.

## T4. What independently detects an incorrect conclusion?

1. Extract the three `uncompiled_source` blocks from `TITANS_W3_FULL_SOLVES.md` using the isolated prefix and suffix table. Check each theorem with implicit binder generation disabled. Inspect its axiom list. Reject any dependency on another open declaration, any unresolved goal or any axiom outside `propext`, `Classical.choice` and `Quot.sound`.

2. Run `verify_titans_w3.py` and `verify_titans_w3_independent.py` separately. Require the counts $0,1,0,1,6,72,2320$, the degree-fiber counts $54,533,6944$ and the degree-nine orders $2,3,2$. One verifier constructs paths to representatives at six vertices. The other computes every directed closure there.

   Compare the invariant results across implementations.

3. In the primary verifier require 5 scope or declaration mutations, 5 expansion mutations, 6 graph mutations and 6 polynomial mutations to fail at their assigned predicates. `reject` accepts only the intended exception with the expected reason. A crash, success on corrupted input or rejection at a different predicate fails the run.

4. Repeat each program with `-I -B`, `-I -O -B` and `-I -B -W error`, both in place and copied into an empty directory without references. Require successful exit, byte-identical stdout across modes within each setting, zero stderr bytes and zero bytecode caches. Detaching the sources may change only provenance reporting.

   Check every file in `SHA256SUMS.txt` after the last edit.

A failed test reopens the first premise that produced the discrepancy. Repeat all downstream tests after correction. The finite checks exercise witnesses and obstructions. The universal conclusions follow from the mathematical proofs and their Lean counterparts.
