# Matching entropy and forced transport

**Both target statements have unconditional Lean proofs.** The matching
bound also holds with coefficient 4. The transport construction uses a
single compact rotation and an open observer.

| Statement from openai/math | Formal result | Status |
|---|---|---|
| MatchingEntropy.lean lines 58-63 | [entropy_main and entropy_four](OAI/MatchingEntropy.lean) | Complete, with the requested coefficient 8 and the stronger coefficient 4 |
| ForcedNavierStokesComputation.lean lines 206-230 | [balanced_three_stack_realization](OAI/ForcedNavierStokesComputation.lean) | Complete, including comparison uniqueness and uniform effectivity |

The source revision is a2bbc6fd79ca59f967fa6599169d1e688ca75185, directory
lean/ComparatorChallenges. [The four checks](RECURSIVE_WHY_PEEL_TROPHY_ANALYSIS.md)
index all 13 source files and explain the 52 exclusions. Both arguments
are independent of upstream proofs. The improved constant refers to
the supplied matching statement. No publication priority is claimed.

## Matching entropy

Let H be the entropy of the edge marginals, and J the largest entropy
of a matching law with those marginals. For every eligible graph and every
point in its matching polytope the checked estimate is
\[
       H-J \le 4m(1-\exp(-H/m)).
\]
The right side is nonnegative, so doubling it gives the exact comparator
conclusion. Both declarations quantify over arbitrary finite vertex and
edge types. Parallel edges remain distinct, and zero marginals are allowed.

[The mathematical argument](MATCHING_ENTROPY_ARGUMENT.md) obtains coefficient
3 by a sharper contraction bound. Its final section explains the alternative
formal proof with coefficient 4. The decisive step in both proofs is to
bound the dimension of the feasible directions twice at a hypothetical
positive maximum. The graph gives a lower bound and the entropy variation
gives an incompatible upper bound.

| Local sources in OAI | Role in the checked proof |
|---|---|
| Entropy, Attainment | Finite laws, entropy bounds, closedness of optimal laws, attainment and full attainable support |
| Variation, Trace | Opposite perturbations, first and second derivatives, the variance sum and weighted orthonormal directions |
| Necessity, Cuts | Matching parity and the two uncrossing identities for tight odd cuts |
| Laminar, Tangent | Size of a nested family, annihilation of all tight cuts and rank-nullity |
| Integrality | Tutte's condition on the positive support, extreme points and induction on vertex count |
| ContractGraph, Glue, Contraction | Label-preserving contractions and coupling with identical crossing labels |
| GraphEntropy, MatchingEntropy | Combination of all inputs and the exact theorem |

The final theorem discharges the hypotheses of the intermediate reductions.
The primal feasible set is the convex hull of actual indicators in the
source. In particular, the description by odd cuts is proved locally.

## Forced transport

[The mathematical argument](FORCED_TRANSPORT_ARGUMENT.md) describes a
smooth rotation controlled by a uniformly approximable dyadic signal.
A nonhalting input leaves the particle on the boundary of the open box.
A halt moves it strictly inside. The repeated field is zero.

| Local sources in OAI | Checked scope |
|---|---|
| Transport | Definitions through nameOracle |
| Halt, Simulation | Freezing, bounded simulation on encoded inputs and a single computable rational name evaluator |
| Rotation, Spin | All initial labels, observer equivalence and divergence cancellation |
| Localization, Comparison | Smoothness, support, mixed bounds, the forced equation and function space membership |
| Pulse, Detection | The concrete velocity, flow, forces and detection theorem |
| Rational, Exponential | Computable rational arithmetic, exponential enclosures and a name of pi |
| Jet, JetFields | Symbolic differentiation with the exact time and spatial derivative conventions |
| AtomBound, Atom | Uniform integer bounds and rational names for all scalar factors |
| JetBounds, JetCompute, Effective | Propagation of errors, computable evaluation and all three effective families |
| EnergyBasic, SpatialEstimate, Energy, Uniqueness | Whole-space integration by parts, viscous absorption, energy decay and spatially constant pressure |
| Oracle | Conversion of rational numberings, affine derivatives, and both viscosity clauses |
| TransportReduction, ForcedNavierStokesComputation | The final application supplies all four hypotheses of the reduction |

The signal is zero for a nonhalting machine. For a first stop at index
$N$ it is $2^{-N-1}$. A bounded simulation computes it to any requested
precision. The terminal angle is $\pi/2$ plus this signal. A positive
increment moves the fixed particle strictly inside the box. The construction
meets the formal statement, which permits a zero repeated field. It does
not assert that a continuing flow simulates individual machine steps.

## Verification and provenance

The delivery is uncompiled_source. The 39 source modules were separately
elaborated with autoImplicit disabled against the pinned Mathlib cache.
No compiled artifacts are included. The only external import is Mathlib.
A joint import of OAI.MatchingEntropy and OAI.ForcedNavierStokesComputation
checked fresh examples with the upstream propositions. The axiom reports
for entropy_main, entropy_four, balanced_three_stack_realization,
comparison_unique and Jet.effective_models list only propext,
Classical.choice and Quot.sound.

The statement definition blocks are retained in OAI/Transport.lean and
OAI/Entropy.lean. Both final declaration headers reproduce the source
exactly. The upstream license accompanies these statements. Earlier proof trees inspected for
the withdrawn pair were excluded. No upstream proof implementation is an
import or a dependency.

The primary verifier compares both statements and checks integer ranks
on all 5733 nonempty faces generated by the 32767 nonempty subsets of
perfect matchings on six vertices. It also tests support, contraction,
the dyadic signal, differential polynomials, the forcing algebra, rational
enclosures, polynomial error propagation and viscous absorption.
The [independent audit](TROPHY_ANALYSIS_ADVERSARIAL_AUDIT.md) describes
the separate verifier and its negative tests. These finite checks cover
particular examples. Both unrestricted results rest on the proof terms.

~~~sh
for script in verify_trophy_analysis_physics.py verify_trophy_analysis_physics_independent.py
do
  python3 -I -B "$script"
  python3 -I -O -B "$script"
  python3 -I -B -W error "$script"
done
sha256sum -c SHA256SUMS.txt
~~~

Each script must give identical stdout across modes within each reference
configuration, empty stderr and status zero. With the optional refs tree
absent, the local checks still run and the source comparisons are skipped.

### Direct proof replay

Use the toolchain in `lean-toolchain` with the compiled dependencies of
the Mathlib revision in `lakefile.toml` already on `LEAN_PATH`. From the
source directory the following shell commands check each file in
dependency order and place the resulting objects in a temporary directory.

~~~sh
set -eu
out=$(mktemp -d)
mkdir "$out/OAI"
export LEAN_PATH="$out:$LEAN_PATH"
for unit in Entropy Attainment Variation Trace Cuts Necessity Laminar \
    Tangent Integrality ContractGraph Glue Contraction GraphEntropy \
    MatchingEntropy Transport Localization Rotation Spin Halt Simulation \
    Comparison Pulse Detection Oracle Rational Exponential EnergyBasic \
    Energy SpatialEstimate Uniqueness TransportReduction Jet JetFields \
    JetCompute AtomBound Atom JetBounds Effective ForcedNavierStokesComputation
do
  lean -DautoImplicit=false -o "$out/OAI/$unit.olean" "OAI/$unit.lean"
done
cat > "$out/Check.lean" <<'CHECK'
import OAI.MatchingEntropy
import OAI.ForcedNavierStokesComputation
#print axioms OAI.MatchingEntropy.entropy_main
#print axioms OAI.MatchingEntropy.entropy_four
#print axioms OAI.BalancedTransport.balanced_three_stack_realization
CHECK
lean -DautoImplicit=false "$out/Check.lean"
~~~
